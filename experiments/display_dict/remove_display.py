#!/usr/bin/env python3
"""YAML から display を除く（ADR 0018 の移行の段 d）。1 回だけ実行する移行の道具。
ノード・個体・基礎の関係・軸の display を、書式を保ったまま除き、除いたあとの構造が「元から display だけを除いたもの」と一致することを確かめる。
文法（syntax.yaml の grammar）の display と、ノード display（表示語）も除く。"""
import copy, glob, re
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
V = r"""(?:'(?:[^']|'')*'|"(?:[^"\\]|\\.)*"|[^,}\n]+)"""
FLOW_FIRST = re.compile(r"\{display: " + V + r", ")
FLOW_LATER = re.compile(r", display: " + V + r"(?=[,}])")
FLOW_ONLY = re.compile(r"\{display: " + V + r"\}")
BLOCK = re.compile(r"^[ ]+display: [^\n]*\n", re.M)


def strip_struct(D):
    D = copy.deepcopy(D)
    if D.get("domain") == "syntax":   # 文法の語としてのノード display（表示語）は、辞書の語に置き換わる
        (D.get("nodes") or {}).pop("display", None)
    for sec in ("nodes", "individuals", "base", "axes"):
        for x in (D.get(sec) or {}).values():
            if isinstance(x, dict):
                x.pop("display", None)
    return D


def main():
    n = 0
    for p in sorted(glob.glob(str(ROOT / "cscl/library/*/*.yaml"))):
        s0 = Path(p).read_text(encoding="utf-8")
        s = FLOW_ONLY.sub("{}", FLOW_LATER.sub("", FLOW_FIRST.sub("{", s0)))
        s = BLOCK.sub("", s)
        if "domain: syntax" in s0:   # 文法の節の語から display を除く
            s = re.sub(r"(\n  (?:nodes|base|axes|individuals): \[)display, ", r"\1", s)
            s = re.sub(r"(\n  individuals: \[is), display,", r"\1,", s)
        a, b = yaml.safe_load(s0) or {}, yaml.safe_load(s) or {}
        if "domain: syntax" in s0:
            g = a["grammar"]
            for k in ("nodes", "base", "axes", "individuals"):
                g[k] = [w for w in g[k] if w != "display"]
        assert strip_struct(a) == b, p
        n += s0.count("display") - s.count("display")
        Path(p).write_text(s, encoding="utf-8")
    print("除いた display:", n)


main()
