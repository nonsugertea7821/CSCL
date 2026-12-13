#!/usr/bin/python3 -I
"""Watch editor-independent file changes, and record the checkout on exit."""
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time

sys.path.insert(0, "/usr/local/lib/cscl")
from gate import check, changed

logs = Path.home() / ".cscl-logs"
logs.mkdir(exist_ok=True)
done = threading.Event()


def watch():
    seen = {}
    while not done.wait(1):
        try:
            for p in changed("HEAD"):
                if p.suffix != ".lean" and p.name != "results.md" and p.parent != Path("docs/adr"):
                    continue
                stamp = p.stat().st_mtime_ns
                if seen.get(p) != stamp:
                    seen[p] = stamp
                    if check(p, compile_lean=False):
                        print("CSCL check:", p, file=sys.stderr, flush=True)
        except (OSError, subprocess.SubprocessError) as error:
            print(error, file=sys.stderr)


def summary():
    for args in (["status", "--short", "--branch"], ["branch", "-avv"],
                 ["log", "--oneline", "--branches", "--not", "--remotes"]):
        subprocess.run(["git", "--no-optional-locks", *args], check=True)
    for p in sorted((Path.home() / ".cscl-experiments").glob("*/runs/*/result.json")):
        print(p.parent.name, json.loads(p.read_text())["status"])
    for p in (Path.home() / ".cscl-experiments").glob("*/runs/*/pending"):
        print(p.parent.name, "pending/interrupted")


def notifications():
    # One snapshot per session. No background GitHub requests.
    cache = logs / "prs.json"
    try:
        if subprocess.run(["gh", "auth", "status"], capture_output=True, timeout=8).returncode:
            return
        result = subprocess.check_output(["gh", "pr", "list", "--repo", "nonsugertea7821/CSCL",
            "--state", "all", "--limit", "30", "--json", "number,state,headRefOid,reviewDecision,updatedAt,statusCheckRollup"],
            timeout=15)
        current = {str(p["number"]): p for p in json.loads(result)}
        old = json.loads(cache.read_text()) if cache.exists() else {}
        for number, pr in current.items():
            if pr != old.get(number) and (old or pr["state"] == "OPEN"):
                print("PR", number, pr["state"], pr["reviewDecision"],
                      [item.get("conclusion") or item.get("state") or item.get("status")
                       for item in pr["statusCheckRollup"] or []], flush=True)
        cache.write_text(json.dumps(current))
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print("PR snapshot:", error, file=sys.stderr)


def record():
    path = logs / (str(time.time_ns()) + ".log")
    with path.open("w") as out:
        for command in (["git", "rev-parse", "HEAD"], ["git", "status", "--short", "--branch"],
                        ["git", "log", "--oneline", "--branches", "--not", "--remotes"],
                        ["cscl-gate"]):
            print(*command, file=out, flush=True)
            code = subprocess.call(command, stdout=out, stderr=out)
            print("exit", code, file=out, flush=True)
    print("CSCL log:", path, flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "status":
        summary()
    elif sys.argv[1] == "record":
        record()
    else:
        notifications()
        thread = threading.Thread(target=watch, daemon=True)
        thread.start()
        try:
            rc = subprocess.call(sys.argv[1:])
        finally:
            done.set()
            thread.join(timeout=2)
        sys.exit(rc)
