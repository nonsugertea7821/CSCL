#!/usr/bin/python3 -I
"""Unprivileged client and disposable runner. Only ASCII frames cross PowerShell."""
import argparse
import base64
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import uuid

OWNER = os.getenv("CSCL_AGENT")
ROOT = Path.home() / ".cscl-experiments"
LIMIT = 8 << 20
OUTPUT = 1 << 20
FRAME = 18 << 20
LIMITS = dict(seconds=5, cpu=1, memory_mib=256, pids=32, tmpfs_mib=16,
              input_bytes=LIMIT, output_bytes=OUTPUT, concurrent_per_agent=1)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(data):
    return base64.b64encode(data).decode("ascii")


def decode(text):
    return base64.b64decode(text, validate=True)


def frame(value):
    data = encode(json.dumps(value).encode())
    if len(data) > FRAME:
        raise ValueError("message too large")
    return data


def receive():
    return json.loads(decode(sys.stdin.buffer.readline(FRAME + 2).strip()))


def relative(name):
    if (not name or name.startswith("/") or len(name) > 512
            or any(piece in ("", ".", "..") for piece in name.split("/"))):
        raise ValueError("expected relative file path")
    return name


def snapshot(root, limit):
    files = {}
    for count, path in enumerate(root.rglob("*")):
        if count >= 256 or path.is_symlink():
            raise ValueError("up to 256 entries, regular files only")
        if path.is_dir():
            continue
        if not path.is_file():
            raise ValueError("special file")
        with path.open("rb") as stream:
            data = stream.read(limit + 1)
        limit -= len(data)
        if limit < 0:
            raise ValueError("file budget exceeded")
        files[relative(path.relative_to(root).as_posix())] = encode(data)
    return files


def materialize(root, files):
    for name, data in files.items():
        path = root / relative(name)
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(decode(data))


def child_limits():
    resource.setrlimit(resource.RLIMIT_FSIZE, (OUTPUT, OUTPUT))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def execute(req, directory):
    """Called only inside a fresh, network-isolated, read-only Docker container."""
    work = directory / "work"
    work.mkdir()
    files = req["files"]
    program = relative(req["program"])
    binary = decode(files[program])
    if binary[:6] != b"\x7fELF\x02\x01" or binary[18:20] != b"\x3e\x00":
        raise ValueError("expected x86-64 ELF")
    materialize(work, files)
    executable = work / program
    executable.chmod(0o500)
    result = dict(status="finished", timeout=False, exit_code=None, signal=None)
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        proc = subprocess.Popen([str(executable), *req["args"]], cwd=work, env={},
                                stdin=subprocess.PIPE, stdout=out, stderr=err,
                                start_new_session=True, preexec_fn=child_limits)
        try:
            proc.communicate(decode(req["stdin"]), timeout=5)
        except subprocess.TimeoutExpired:
            result.update(status="timeout", timeout=True)
        finally:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
        if not result["timeout"]:
            result["signal" if proc.returncode < 0 else "exit_code"] = abs(proc.returncode)
        for key, stream in (("stdout", out), ("stderr", err)):
            stream.seek(0)
            raw = stream.read(OUTPUT)
            result[key] = raw.decode(errors="replace")
            result[key + "_base64"] = encode(raw)
    final = snapshot(work, LIMIT + OUTPUT)
    result["files"] = {k: v for k, v in final.items() if files.get(k) != v}
    if sum(len(decode(v)) for v in result["files"].values()) > OUTPUT:
        raise ValueError("changed files exceed 1 MiB")
    result["deleted"] = sorted(files.keys() - final.keys())
    return result


def store(path, obj):
    temp = path.with_suffix(".new")
    temp.write_text(json.dumps(obj, ensure_ascii=True))
    temp.replace(path)


def load(path):
    return json.loads(path.read_text())


def owned(identifier):
    if not re.fullmatch(OWNER + "-[0-9a-f]{32}", identifier):
        raise PermissionError("wrong owner or invalid ID")
    return ROOT / identifier


def unique():
    return OWNER + "-" + uuid.uuid4().hex


def pending():
    return [p for p in ROOT.glob(OWNER + "-*/runs/*/pending")]


def finish(run, result):
    metadata = load(run / "environment.json")
    output = run / "output"
    files = result.pop("files", {})
    output.mkdir(exist_ok=True)
    materialize(output, files)
    metadata["outputs"] = {k: digest(decode(v)) for k, v in files.items()}
    metadata["result"] = str(run / "result.json")
    result.update(output=str(output), run_id=run.name, environment=str(run / "environment.json"))
    store(run / "environment.json", metadata)
    store(run / "result.json", result)
    (run / "pending").unlink()


def relay(mode, identifier=None):
    if mode == "next":
        while True:
            for marker in pending():
                run = marker.parent
                if (run / "cancel").exists():
                    finish(run, {"status": "stopped"})
                    continue
                print(run.name + " " + marker.read_text(), flush=True)
                return
            time.sleep(.25)
    elif mode == "recover":
        for marker in pending():
            finish(marker.parent, {"status": "interrupted"})
    else:
        owned(identifier)
        run = next(ROOT.glob(OWNER + "-*/runs/" + identifier))
        if mode == "cancelled":
            print(int((run / "cancel").exists()))
        elif mode == "deliver":
            try:
                finish(run, receive())
            except Exception as error:
                finish(run, {"status": "error", "message": str(error)[:200]})
        elif mode in ("error", "stopped"):
            finish(run, {"status": mode})


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def submit(exp, opts, argv):
    if pending():
        raise ValueError("busy: " + pending()[0].parent.name)
    if not argv:
        raise ValueError("run ID -- relative-program [arguments]")
    files = snapshot(exp / "work", LIMIT)
    if opts.take:
        previous = exp / "runs" / owned(opts.take[0]).name
        result = load(previous / "result.json")
        for name in opts.take[1:]:
            if relative(name) in result.get("deleted", []):
                files.pop(name, None)
            else:
                path = previous / "output" / name
                if path.resolve().is_relative_to((previous / "output").resolve()) and path.is_file():
                    files[name] = encode(path.read_bytes())
                else:
                    raise ValueError("expected output of previous run")
    program = relative(argv[0])
    raw = {k: decode(v) for k, v in files.items()}
    stdin = sys.stdin.buffer.read(LIMIT + 1) if opts.stdin else b""
    if len(stdin) + sum(map(len, raw.values())) > LIMIT:
        raise ValueError("input budget exceeded")
    payload = frame(dict(files=files, program=program, args=argv[1:], stdin=encode(stdin)))
    metadata = dict(source=git("rev-parse", "HEAD"), source_url=git("remote", "get-url", "origin").split("@")[-1],
                    image=os.getenv("CSCL_IMAGE"), image_source="cscl-dev:current",
                    program=program, args=argv[1:], sha256=digest(raw[program]), limits=LIMITS,
                    inputs={k: digest(v) for k, v in raw.items()}, stdin=digest(stdin),
                    tools={"python": sys.version.split()[0], "git": git("--version")})
    versions = Path("/usr/local/share/cscl-versions")
    if versions.exists():
        metadata["tools"]["build"] = versions.read_text().splitlines()
    run = exp / "runs" / unique()
    run.mkdir()
    store(run / "environment.json", metadata)
    temp = run / "request"
    temp.write_text(payload)
    temp.rename(run / "pending")
    return dict(run_id=run.name, status="pending")


def command():
    args = sys.argv[1:]
    idx = args.index("--") if "--" in args else len(args)
    parser = argparse.ArgumentParser(prog="cscl-exp")
    parser.add_argument("action", choices="create list inspect run result stop reset destroy".split())
    parser.add_argument("id", nargs="?")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--stdin", action="store_true")
    parser.add_argument("--take", nargs="+")
    parser.add_argument("--wait", action="store_true")
    opts = parser.parse_args(args[:idx])
    action = opts.action
    if action == "list":
        return [load(p) for p in ROOT.glob(OWNER + "-*/info.json")]
    if not opts.id:
        parser.error("name or ID required")
    if action == "create":
        exp = owned(unique())
        exp.mkdir()
        (exp / "work").mkdir()
        (exp / "runs").mkdir()
        info = dict(id=exp.name, path=str(exp / "work"), name=opts.id)
        store(exp / "info.json", info)
        return info
    exp = owned(opts.id)
    if action in ("result", "stop"):
        run = next(ROOT.glob(OWNER + "-*/runs/" + opts.id), None)
        if not run:
            raise ValueError("unknown run")
        if action == "stop":
            (run / "cancel").touch()
        end = time.monotonic() + (60 if opts.wait else 0)
        while (run / "pending").exists() and time.monotonic() < end:
            time.sleep(.2)
        if (run / "result.json").exists():
            return load(run / "result.json")
        return dict(status="pending", run_id=opts.id)
    if not (exp / "info.json").is_file():
        raise ValueError("unknown experiment")
    if action == "inspect":
        return dict(**load(exp / "info.json"), runs=sorted(p.name for p in (exp / "runs").iterdir()))
    with (ROOT / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if action == "run":
            return submit(exp, opts, args[idx+1:])
        for path in (exp / "runs").glob("*/pending"):
            raise ValueError("busy: " + path.parent.name)
        if action == "reset":
            shutil.rmtree(exp / "work")
            (exp / "work").mkdir()
        elif action == "destroy":
            shutil.rmtree(exp)
        return dict(id=opts.id, status=action)


if __name__ == "__main__":
    os.umask(0o077)
    if sys.argv[1:] == ["_execute"]:
        if os.getenv("CSCL_RUNNER") != "1" or os.getuid() == 0:
            sys.exit("isolated runner only")
        try:
            with tempfile.TemporaryDirectory() as temp:
                print(frame(execute(receive(), Path(temp))))
        except Exception as ex:
            print(frame(dict(status="error", message=str(ex)[:200])))
    elif OWNER in ("claude", "codex"):
        ROOT.mkdir(exist_ok=True)
        try:
            if sys.argv[1:2] == ["_relay"]:
                relay(*sys.argv[2:])
            else:
                print(json.dumps(command(), ensure_ascii=True))
        except Exception as ex:
            sys.exit(str(ex))
    else:
        sys.exit("use cscl-dev")
