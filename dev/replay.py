#!/usr/bin/python3 -I
"""Replay #43 from exp/ap-machine-code-first@342a2b5 (encode + elf)."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import yaml

HERE = Path(__file__).resolve().parent
REG_MOV = {"rax": 0xB8, "rdi": 0xBF}
EXPECTED = "d93aa7e7fd49e17fb09ac7cd6b0cd0776dea9e40503595ae28b1abf7c71c48c7"

def encode(run):
    """CSCL の実行の記録の歩みを、バイト列にする。個体名 vNN の NN が値（言語に数がないため、名前の規約で読む）。"""
    code = b""
    for st in run["steps"]:
        verb = st["is"].split(".")[-1]
        if verb == "v_load":
            code += bytes([REG_MOV[st["from"]]]) + struct.pack("<I", int(st["to"][1:]))
        elif verb == "v_exit":
            code += bytes([0x0F, 0x05])
    return code


def elf(code):
    base, off = 0x400000, 64 + 56
    eh = b"\x7fELF" + bytes([2, 1, 1, 0]) + b"\0" * 8 + struct.pack("<HHIQQQIHHHHHH", 2, 62, 1, base + off, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    ph = struct.pack("<IIQQQQQQ", 1, 5, 0, base, base, off + len(code), off + len(code), 0x1000)
    return eh + ph + code


def generate():
    data = elf(encode(yaml.safe_load((HERE / "exit42.yaml").read_text())))
    if hashlib.sha256(data).hexdigest() != EXPECTED:
        raise ValueError("exit42 digest changed")
    return data


def exp(*args):
    return json.loads(subprocess.check_output(["cscl-exp", *args]))


def run_elf(code):
    info = exp("create", "ap")
    binary = elf(code)
    (Path(info["path"]) / "program").write_bytes(binary)
    run = exp("run", info["id"], "--", "program")
    result = exp("result", run["run_id"], "--wait")
    if result["status"] != "finished":
        raise RuntimeError(result)
    print(json.dumps(result))
    return result["exit_code"]


if __name__ == "__main__":
    data = generate()
    if sys.argv[1:] == ["--generate"]:
        import base64
        print(base64.b64encode(data).decode())
    else:
        if run_elf(data[120:]) != 42:
            sys.exit("expected exit 42")
        print("PASS exit42", EXPECTED)
