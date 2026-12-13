import base64
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

DEV = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(DEV))
import experiment as api
import replay


class Experiments(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.info = self.cli("create", "same")
        self.id = self.info["id"]
        self.work = Path(self.info["path"])
        (self.work / "exit").write_bytes(replay.generate())

    def cli(self, *args, owner="codex", fail=False, data=b""):
        p = subprocess.run([sys.executable, str(DEV / "experiment.py"), *args],
                           env=dict(os.environ, CSCL_AGENT=owner, HOME=str(self.home)),
                           input=data, capture_output=True, timeout=10)
        if fail:
            self.assertNotEqual(p.returncode, 0)
            return p.stderr.decode()
        self.assertEqual(p.returncode, 0, p.stderr)
        return json.loads(p.stdout)

    def run_once(self, program, *args, opts=(), data=b""):
        rid = self.cli("run", self.id, *opts, "--", program, *args, data=data)["run_id"]
        pending = self.work.parent / "runs" / rid / "pending"
        req = json.loads(base64.b64decode(pending.read_bytes()))
        with tempfile.TemporaryDirectory() as tmp:
            result = api.execute(req, Path(tmp))
        api.finish(pending.parent, result)
        return self.cli("result", rid)

    def test_replay_and_isolation(self):
        self.assertNotEqual(self.cli("create", "same")["id"], self.id)
        self.assertIn("owner", self.cli("destroy", self.id, owner="claude", fail=True))
        result = self.run_once("exit")
        self.assertEqual(result["exit_code"], 42)
        self.assertEqual(api.load(Path(result["environment"]))["sha256"], replay.EXPECTED)
        self.cli("reset", self.id)
        self.assertFalse(list(self.work.iterdir()))
        self.cli("destroy", self.id)
        self.assertFalse(self.work.exists())

    def test_io(self):
        (self.work / "shell").write_bytes(Path("/bin/sh").read_bytes())
        (self.work / "input").write_text("original")
        result = self.run_once("shell", "-c", 'read x; printf "%s:%s:%s" "$x" "$1" "$2"; echo err >&2; echo hi > made; echo changed > input',
                               "_", "", "a b", opts=["--stdin"], data=b"test\n")
        self.assertEqual((result["stdout"], result["stderr"]), ("test::a b", "err\n"))
        self.assertEqual((self.work / "input").read_text(), "original")
        self.assertFalse((self.work / "made").exists())
        result = self.run_once("shell", "-c", "cat made input", opts=["--take", result["run_id"], "made"])
        self.assertEqual(result["stdout"], "hi\noriginal")
        self.assertEqual(self.run_once("shell", "-c", "kill -TERM $$")["signal"], 15)
        self.assertTrue(self.run_once("shell", "-c", "sleep 10")["timeout"])

    def test_interruption(self):
        rid = self.cli("run", self.id, "--", "exit")["run_id"]
        for action in ("reset", "destroy", "run"):
            self.assertIn(rid, self.cli(action, self.id, fail=True))
        self.cli("stop", rid)
        self.assertTrue((self.work.parent / "runs" / rid / "cancel").exists())
        self.cli("stop", rid, owner="claude", fail=True)
        self.assertTrue((self.work / "exit").exists())

    def test_limits(self):
        for path in ("../file", "/file", "a//b", "a/./b"):
            with self.assertRaises(ValueError):
                api.relative(path)
        (self.work / "link").symlink_to("/etc/passwd")
        self.cli("run", self.id, "--", "exit", fail=True)
        (self.work / "link").unlink()
        with (self.work / "huge").open("wb") as stream:
            stream.truncate(api.LIMIT + 1)
        self.cli("run", self.id, "--", "exit", fail=True)


if __name__ == "__main__":
    unittest.main()
