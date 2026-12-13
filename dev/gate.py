#!/usr/bin/python3 -I
"""Run the same checks on changed files during sessions and in CI."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys


def changed(base):
    paths = set()
    for cmd in (["diff", "--no-renames", "--name-only", "-z", "--diff-filter=ACMRT", base],
                ["ls-files", "-z", "--others", "--exclude-standard"]):
        paths.update(subprocess.check_output(["git", *cmd]).decode().split("\0"))
    return [Path(p) for p in sorted(paths) if p and Path(p).is_file()]


def check(path, compile_lean=True):
    limits = Path("cscl/bootstrap/limits")
    if path.name == "results.md":
        cmd = ["python3", str(limits / "check_limits.py"), str(path)]
    elif path.parent == Path("docs/adr") and path.suffix == ".md" and path.name != "README.md":
        cmd = ["python3", str(limits / "check_adr_negation.py"), str(path)]
    elif path.suffix == ".lean":
        hook = Path(".claude/hooks/lean_warn.py")
        if hook.exists():
            subprocess.run(["python3", str(hook)], text=True, check=True,
                           input=json.dumps({"tool_input": {"file_path": str(path)}}))
        if not compile_lean:
            return 0
        pin = next((p / "lean-toolchain" for p in path.parents if (p / "lean-toolchain").is_file()), None)
        if not pin or not re.fullmatch(r"leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+", pin.read_text().strip()):
            print(f"{path}: specify leanprover/lean4:vX.Y.Z in lean-toolchain", flush=True)
            return 1
        return subprocess.call(["elan", "run", "--install", pin.read_text().strip(), "lean", "./" + path.name], cwd=path.parent)
    else:
        return 0
    return subprocess.call(cmd)


def post_tool():
    # Only messages go back to the model. The required gate runs separately.
    json.load(sys.stdin)
    proc = subprocess.run([sys.executable, __file__, "--advisory"],
                          capture_output=True, text=True)
    messages = []
    for line in proc.stdout.splitlines():
        if line.startswith("{"):
            messages.append(json.loads(line).get("systemMessage", ""))
    if proc.returncode:
        messages.append((proc.stdout + proc.stderr)[-2500:])
    if messages:
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "PostToolUse",
                                                "additionalContext": "\n".join(messages)}}))


if __name__ == "__main__":
    if sys.argv[1:] == ["--hook"]:
        post_tool()
        sys.exit(0)
    parser = argparse.ArgumentParser()
    parser.add_argument("--advisory", action="store_true")
    parser.add_argument("--base", default="HEAD")
    parser.add_argument("--all", action="store_true")
    options = parser.parse_args()
    paths = ([Path(p) for p in subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0") if p]
             if options.all else changed(options.base))
    sys.exit(int(any([check(p, not options.advisory) for p in paths])))
