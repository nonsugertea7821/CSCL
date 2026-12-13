"""Append a bounded, content-addressed payload to the Windows Rust installer."""
import hashlib
import json
from pathlib import Path
import shutil
import struct
import sys
import tomllib

VERSION = tomllib.loads(Path("Cargo.toml").read_text())["package"]["version"]
NAME = f"CSCL-dev-env-Installer-v{VERSION}-windows-x64.exe"


def package(stub, bundle, dest):
    audit = json.loads((bundle / "audit.json").read_text())
    inputs = {"bin/" + name: bundle / name for name in
              ("audit.json", "cscl-dev.exe", "image.tar", "Cargo.lock", "package-lock.json")}
    for path in Path("management").iterdir():
        inputs["management/" + path.name.removesuffix(".in")] = path
    for path in Path("windows/option").glob("*.ps1"):
        inputs["bin/" + path.as_posix()] = path
    for path in [Path("Cargo.toml"), Path("package.json"), Path("rust-toolchain.toml"),
                 Path("Dockerfile"), Path("build.rs"), *Path("src").rglob("*.rs"), *Path("tests").glob("*.rs")]:
        inputs["repair/" + path.as_posix()] = path
    entries = []
    dest.mkdir(exist_ok=True)
    target = dest / NAME
    with target.open("xb") as output:
        with stub.open("rb") as stream:
            shutil.copyfileobj(stream, output)
        offset = output.tell()
        for name, path in sorted(inputs.items()):
            digest = hashlib.sha256()
            with path.open("rb") as stream:
                while data := stream.read(1024 * 1024):
                    output.write(data)
                    digest.update(data)
            entries.append([name, path.stat().st_size, digest.hexdigest()])
        meta = json.dumps(dict(version=VERSION, revision=audit["revision"], offset=offset,
                               entries=entries), separators=(",", ":")).encode()
        output.write(meta)
        output.write(struct.pack("<Q", len(meta)))
        output.write(b"CSCLENV1")
        if output.tell() >= 2**31:
            raise ValueError("installer exceeds the release asset limit")
    print(target)


if __name__ == "__main__":
    package(*map(Path, sys.argv[1:]))
