"""Transfer one Linux x86-64 executable as ASCII across Windows PowerShell."""
import base64
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys

LIMIT = 8 * 1024 * 1024


def send(name):
    root = Path("/home/ubuntu/CSCL")
    path = (root / name).resolve(strict=True)
    if not path.is_relative_to(root) or not path.is_file():
        raise ValueError("expected a regular file below CSCL")
    with path.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise ValueError("ELF exceeds 8 MiB")
    print(base64.b64encode(data).decode("ascii"))


def run():
    data = base64.b64decode(sys.stdin.buffer.read(12 * 1024 * 1024).strip(), validate=True)
    if not (20 <= len(data) <= LIMIT and data.startswith(b"\x7fELF\x02\x01")
            and data[18:20] == b"\x3e\x00"):
        raise ValueError("expected a Linux x86-64 ELF")
    path = Path("/tmp/program")
    path.write_bytes(data)
    path.chmod(0o500)
    print("sha256", hashlib.sha256(data).hexdigest(), flush=True)
    for key, limit in [(resource.RLIMIT_CPU, 3), (resource.RLIMIT_AS, 128 << 20),
                       (resource.RLIMIT_NPROC, 16), (resource.RLIMIT_CORE, 0)]:
        resource.setrlimit(key, (limit, limit))
    try:
        child = subprocess.run([str(path)], cwd="/tmp", env={}, timeout=5,
                               stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        sys.exit("ELF timeout")
    print("exit" if child.returncode >= 0 else "signal", abs(child.returncode))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        send(sys.argv[1])
    else:
        run()
