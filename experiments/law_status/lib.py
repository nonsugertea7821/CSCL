"""#154・#155 の lib.py の複製（複製元: exp/law-differentiation の experiments/law_differentiation/lib.py）。#154・#155 の共通部品。リポジトリ（cscl/ と cscl.yaml）を results/tmp/<名前>/ に複製し、複製の中で型検査を走らせる。"""
import json, re, shutil, subprocess, sys
from pathlib import Path
import daxlib
from daxlib import WORLDS, domain_text, rule, KIND, SCALE, SAME, _triple
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TMP = HERE / "results" / "tmp"

def make_copy(name, syntax_edit=None, checker_edit=None):
    """cscl/ と cscl.yaml を複製する。syntax_edit(text)->text は syntax.yaml を、checker_edit(text)->text は type_checker.py を変える。"""
    d = TMP / name
    if d.exists(): shutil.rmtree(d)
    d.mkdir(parents=True)
    shutil.copytree(ROOT / "cscl", d / "cscl", ignore=shutil.ignore_patterns("__pycache__", "trial"))
    shutil.copy(ROOT / "cscl.yaml", d / "cscl.yaml"); shutil.copy(ROOT / "cscl.sig_class.yaml", d / "cscl.sig_class.yaml")
    if syntax_edit:
        p = d / "cscl/library/syntax/syntax.yaml"; p.write_text(syntax_edit(p.read_text(encoding="utf-8")), encoding="utf-8")
    if checker_edit:
        p = d / "cscl/bootstrap/type_checker/type_checker.py"; p.write_text(checker_edit(p.read_text(encoding="utf-8")), encoding="utf-8")
    return d

CFG = """root: cscl/library/signature/signature.yaml
library:
{extra}  - cscl/library/ontology/*.yaml
  - cscl/library/syntax/*.yaml
  - cscl/library/runtime/*.yaml
  - cscl/library/std/*.yaml
  - cscl/library/ja_basic/*.yaml
  - cscl/library/en_basic/*.yaml
include: [dax.yaml]
exclude: []
runs: []
checkers: {{}}
"""

def run_in(d, world, lawtext=None):
    """複製 d の中で、世界 world（と、library 層に置く法則のファイル lawtext）を型検査する。戻り値: 誤りの一覧。"""
    (d / "dax.yaml").write_text(domain_text(world), encoding="utf-8")
    extra = ""
    if lawtext:
        (d / "daxlaw.yaml").write_text(lawtext, encoding="utf-8"); extra = "  - daxlaw.yaml\n"
    (d / "cfg.yaml").write_text(CFG.format(extra=extra), encoding="utf-8")
    out = d / "out.json"
    if out.exists(): out.unlink()
    env = dict(__import__("os").environ, CSCL_CONFIG="cfg.yaml")
    p = subprocess.run([sys.executable, "-I", "-c", daxlib.CODE, "out.json"], cwd=d, env=env, capture_output=True, text=True)
    if not out.exists(): return dict(n_errors=-1, crashed=(p.stderr or p.stdout)[-400:], errors=[], by_law={})
    r = json.loads(out.read_text(encoding="utf-8"))
    by = {}
    for e in r["errors"]:
        m = re.search(r"法則 (\w+)", e); k = m.group(1) if m else "その他"; by[k] = by.get(k, 0) + 1
    return dict(n_errors=len(r["errors"]), crashed=r["crashed"], errors=r["errors"], by_law=by)

def law_file(nodes, individuals, facts, domain="daxlaw"):
    out = [f"domain: {domain}", ""]
    if nodes: out += ["nodes:"] + nodes + [""]
    extra_vars = [f"  var{i}: {{is: variable, display: 変数{i}}}" for i in (6, 7, 8)]
    out += ["individuals:", f"  {domain}: {{is: domain, display: 法則}}"] + extra_vars + individuals + ["", "facts:", f"  - {{is: v_use, from: {domain}, to: syntax}}"] + facts
    return "\n".join(out) + "\n"

# 手順 B の概念（syntax 領域に足す）
NEW_NODES = [
    "  constraint_law: {display: 制約の法則, extends: law_rule, mod: {of: [v_require, from], with: required}}",
    "  derivation_law: {display: 導出の法則, extends: law_rule, mod: {of: [v_derive, from], with: derived}}",
    "  same_sentence: {display: 同じであることを求める文, extends: required, mod: {of: [v_refer, from], with: same}}",
    "  unique_law: {display: 一意性制約の法則, extends: constraint_law, mod: {of: [v_require, from], with: same_sentence}}",
]
NEW_KINDS = ["constraint_law", "derivation_law", "unique_law"]

def syntax_with_nodes(grammar=True, nodes=NEW_NODES, kinds=NEW_KINDS):
    def f(t):
        anchor = [l for l in t.splitlines() if l.startswith("  law_given:")][0]
        t = t.replace(anchor, anchor + "\n" + "\n".join(nodes))
        if grammar:
            g = "  laws: [law_rule, law_given]"
            assert g in t
            t = t.replace(g, "  laws: [law_rule, law_given, " + ", ".join(kinds) + "]")
        return t
    return f

def dax_unique_law(kind="unique_law"):
    ind = [f"  dax_ks_u: {{is: {kind}, display: 次元と換算の比が同じ2つは、同じ名前で書く}}"]
    f = rule("dax_ks_u", [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6"), SCALE("var1", "var4", "var7"), SCALE("var2", "var4", "var8")], [SAME])
    return ind, f
