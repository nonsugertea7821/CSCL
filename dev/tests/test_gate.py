import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

DEV = Path(__file__).resolve().parents[1]


class Gate(unittest.TestCase):
    def test_post_tool_and_required_check(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for path in (".claude/hooks", "cscl/bootstrap/limits"):
                shutil.copytree(DEV.parent / path, root / path)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                            "commit", "-qm", "init", "--allow-empty"], cwd=root, check=True)
            adr = root / "docs/adr/test.md"
            adr.parent.mkdir(parents=True)
            adr.write_text("実行していない。\n")
            (root / "test.lean").write_text("theorem test : count = 1 := by sorry\n")
            (root / "results.md").write_text("## 限界\n- 測れない。\n")
            args = [sys.executable, str(DEV / "gate.py")]
            r = subprocess.run(args, cwd=root, capture_output=True, text=True)
            self.assertEqual(r.returncode, 1)
            for name in ("test.md", "test.lean", "results.md"):
                self.assertIn(name, r.stdout)
            out = subprocess.check_output(args + ["--hook"], cwd=root, input="{}", text=True)
            self.assertIn("test.md", json.loads(out)["hookSpecificOutput"]["additionalContext"])

    def test_push(self):
        with TemporaryDirectory() as tmp:
            gh = Path(tmp) / "gh"
            gh.write_text('#!/bin/sh\necho "$STATE"\n')
            gh.chmod(0o700)
            for branch, state, code in (("main", "open", 1), ("topic", "closed", 1),
                                        ("topic", "open", 0), ("topic", "new", 0)):
                r = subprocess.run(["bash", str(DEV / "push.sh")],
                                   env=dict(os.environ, PATH=tmp + ":" + os.environ["PATH"], STATE=state),
                                   text=True, input=f"local 123 refs/heads/{branch} 456\n", capture_output=True)
                self.assertEqual(r.returncode, code)


if __name__ == "__main__":
    unittest.main()
