"""Exercise the Rust client and a fresh, isolated Docker runner per request."""
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import time
import statistics

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay

image = os.getenv("CSCL_TEST_IMAGE", "cscl-dev:trial-ci")


def cli(*args, data=b""):
    return sp.check_output(["cscl-exp", *args], input=data, timeout=20)


def exp(*args, data=b""):
    return json.loads(cli(*args, data=data))


def execute(key, *args, data=b""):
    run = exp("run", key, *args, data=data)["run_id"]
    rid, frame = cli("_relay", "next").split(b"\n", 1)
    assert rid.decode() == run
    start = time.monotonic_ns()
    output = sp.check_output([
        "docker", "run", "-i", "--rm", "--pull=never", "--network=none",
        "--read-only", "--cap-drop=ALL", "--security-opt=no-new-privileges",
        "--pids-limit=32", "--cpus=1", "--memory=256m", "--memory-swap=256m",
        "--tmpfs", "/tmp:rw,exec,nosuid,nodev,size=16m", "--log-driver=none",
        "--env", "CSCL_RUNNER=1", "--entrypoint", "/usr/bin/timeout",
        image, "-k", "1", "15", "/usr/local/bin/cscl-exp", "_execute"
    ], input=frame, timeout=30)
    elapsed = (time.monotonic_ns() - start) // 1000
    cli("_relay", "deliver", run, data=output)
    result = exp("result", run)
    assert result["status"] != "error", result
    return result, elapsed


with tempfile.TemporaryDirectory() as home:
    os.environ.update(HOME=home, CSCL_AGENT="codex", CSCL_IMAGE=image)
    info = exp("create", "example")
    key, work = info["id"], Path(info["path"])
    assert key != exp("create", "example")["id"]
    assert sp.run(["cscl-exp", "inspect", key.replace("codex", "claude")],
                  capture_output=True).returncode
    (work / "prog").write_bytes(replay.generate())
    times = []
    for _ in range(int(os.getenv("CSCL_REPEAT", "2"))):
        result, duration = execute(key, "--", "prog")
        assert result["exit_code"] == 42, result
        times.append(duration)
        print("exit42", duration, result["elapsed_us"], "us")
    print("Docker us", len(times), statistics.median(times), sorted(times)[(95*len(times)-1)//100])
    sp.run(["gcc", "-x", "c", "-", "-o", work / "io"], check=True, input=br"""
#include <unistd.h>
#include <stdio.h>
#include <string.h>
#include <signal.h>
int main(int argc, char **argv){
 if(argc==1) return raise(SIGTERM);
 if(argc==2) return sleep(10);
 if(getuid()==0 || argc!=3 || *argv[1] || strcmp(argv[2],"a b")) return 1;
 if(!access("/var/run/docker.sock",F_OK) || !access("/",W_OK)) return 2;
 FILE *f=fopen("x","r"); putchar(fgetc(f)); fclose(f);
 f=fopen("x","w"); fputs("b",f); fclose(f);
 int c; while((c=getchar())!=EOF) putchar(c);
 fputs("err",stderr); return 0;
}""")
    (work / "x").write_text("a")
    args = ["--", "io", "", "a b"]
    result, _ = execute(key, "--stdin", *args, data=b"\0\xff")
    assert result["exit_code"] == 0 and result["stderr"] == "err", result
    assert Path(result["stdout_path"]).read_bytes() == b"a\0\xff"
    assert (Path(result["output"]) / "x").read_text() == "b"
    assert execute(key, "--take", result["run_id"], "x", *args)[0]["stdout"] == "b"
    assert (work / "x").read_text() == "a"
    assert execute(key, "--", "io")[0]["signal"] == 15
    assert execute(key, "--", "io", "sleep")[0]["timeout"]
    exp("reset", key)
    assert not list(work.iterdir())
    exp("destroy", key)
    assert not work.exists()
    print("PASS isolated Rust runner")
