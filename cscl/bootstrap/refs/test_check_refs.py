#!/usr/bin/env python3
"""check_refs.py の検査（変異検査）。一時ディレクトリに sha256 形式の履歴を作り、参照が解決する・解決しない場合を確かめる。
使い方: python3 cscl/bootstrap/refs/test_check_refs.py"""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_refs as C

def g(d, *a): return subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x@example.invalid", *a], cwd=d, capture_output=True, text=True)

def make():
    d = Path(tempfile.mkdtemp(prefix="refs_"))
    g(d, "init", "-q", "--object-format=sha256")
    (d / "cscl/toolchain/memory").mkdir(parents=True)
    (d / "cscl/toolchain/memory/memory.yaml").write_text("domain: memory\nindividuals:\n  mem_o_x:\n    is: m_open\n", encoding="utf-8")
    (d / "a.lean").write_text("theorem foo : True := trivial\n", encoding="utf-8")
    (d / "a.md").write_text("本文\n", encoding="utf-8")
    g(d, "add", "-A"); g(d, "commit", "-q", "-m", "c0")
    return d, g(d, "rev-parse", "HEAD").stdout.strip()[:12]

def doc(d, text): (d / "doc.md").write_text(text, encoding="utf-8")
def bad(d): return C.scan(d)["unresolved"]

fails = []
def case(name, ok):
    print(("合格 " if ok else "不合格 ") + name)
    if not ok: fails.append(name)

d, c = make()
doc(d, f"出典 pin:{c}:a.md と node:mem_o_x。"); case("実在する pin と node は解決する", bad(d) == [])
doc(d, f"出典 pin:{c}:none.md。"); case("パスが無い pin は解決しない", len(bad(d)) == 1)
doc(d, f"出典 pin:{c}:a.lean#foo。"); case("定理名が 1 つの pin は解決する", bad(d) == [])
doc(d, f"出典 pin:{c}:a.lean#bar。"); case("定理名が無い pin は解決しない", len(bad(d)) == 1)
doc(d, "出典 node:mem_o_none。"); case("記憶に無い node は解決しない", len(bad(d)) == 1)
doc(d, "出典 pin:ffffffffffff:a.md。"); case("存在しない commit の pin は解決しない", len(bad(d)) == 1)
doc(d, f"旧 #12 と #13。"); r = C.scan(d); case("旧形式 #N を数える", r["legacy"] == 2 and r["unresolved"] == [])
# 参照先が変わったら警告（解決は続く）
doc(d, f"出典 pin:{c}:a.md。"); (d / "a.md").write_text("書き換え\n", encoding="utf-8"); g(d, "add", "-A"); g(d, "commit", "-q", "-m", "c1")
r = C.scan(d); case("参照先が変わると警告し、解決は続く", r["unresolved"] == [] and len(r["changed"]) == 1)
# 参照先を移しても削除しても、固定した commit から解決し続ける（警告は出る）
g(d, "rm", "-q", "a.md"); g(d, "commit", "-q", "-m", "c2"); r = C.scan(d); case("参照先を削除しても pin は解決し、警告する", r["unresolved"] == [] and len(r["changed"]) == 1)
# 祖先でない commit の pin は解決しない
g(d, "checkout", "-q", "-b", "side", c); (d / "side.md").write_text("s\n", encoding="utf-8"); g(d, "add", "-A"); g(d, "commit", "-q", "-m", "side")
sc = g(d, "rev-parse", "HEAD").stdout.strip()[:12]; g(d, "checkout", "-q", "-"); doc(d, f"出典 pin:{sc}:side.md。")
case("HEAD の祖先でない commit の pin は解決しない", len(bad(d)) == 1)
shutil.rmtree(d, ignore_errors=True)
if fails: print("不合格", fails); sys.exit(1)
print("check_refs: ok")
