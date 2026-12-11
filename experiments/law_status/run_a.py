"""手順 A（extends の is-a と地位。#154 の検査器の変更を当てた複製）。使い方: python3 -I experiments/law_status/run_a.py → results/summary_a.json。判定はしない。"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib, daxlib, patch
from lib import *

COMMON = ["  same_sentence: {display: 同じであることを求める文, extends: required, mod: {of: [v_refer, from], with: same}}"]
DIST = "{of: [v_require, from], with: same_sentence}"
VARIANTS = {
 # 地位の概念を式なしで足す
 "S0": COMMON + ["  axiom_law: {display: 公理の法則, extends: law_rule}", "  theorem_law: {display: 定理の法則, extends: law_rule}",
                 f"  distinguishing_axiom_law: {{display: 区別する公理の法則, extends: axiom_law, mod: {DIST}}}"],
 # 地位を、新しい動詞 v_follow（他の法則から導かれる）で限定する
 "S1": COMMON + ["  v_follow: {display: 導かれる, extends: occurrent, from: law_rule, to: law_rule, holds: [{is: refer, from: from, to: to}, {is: depend, from: from, to: to}]}",
                 "  axiom_law: {display: 公理の法則, extends: law_rule, mod: {of: [v_follow, from], with: law_rule, neg: true}}",
                 "  theorem_law: {display: 定理の法則, extends: law_rule, mod: {of: [v_follow, from], with: law_rule}}",
                 f"  distinguishing_axiom_law: {{display: 区別する公理の法則, extends: axiom_law, mod: {DIST}}}"],
}
KINDS = {"S0": ["axiom_law", "theorem_law", "distinguishing_axiom_law"], "S1": ["axiom_law", "theorem_law", "distinguishing_axiom_law"]}
# 内容と地位の両方を持つ概念
P1 = ["  distinguishing_law: {display: 区別する法則, extends: law_rule, mod: %s}" % DIST,
      "  distinguishing_theorem_law: {display: 区別する定理の法則, extends: [distinguishing_law, theorem_law]}"]       # extends を2つ書く
P2 = ["  distinguishing_theorem_law: {display: 区別する定理の法則, extends: theorem_law, mod: %s}" % DIST]               # 地位ごとに内容の概念を別に足す
P3 = ["  distinguishing_law: {display: 区別する法則, extends: law_rule, mod: %s}" % DIST,
      "  distinguishing_theorem_law: {display: 区別する定理の法則, extends: distinguishing_law, mod: {of: [is, to], with: theorem_law}}"]   # 検査器の言葉「AND は属する（is）で限定して書く」に従う（P1 の結果を見て足した）
PAIRS = [("distinguishing_axiom_law", "axiom_law"), ("distinguishing_axiom_law", "theorem_law"), ("distinguishing_axiom_law", "law_rule"),
         ("axiom_law", "theorem_law"), ("distinguishing_theorem_law", "theorem_law"), ("distinguishing_theorem_law", "axiom_law"), ("distinguishing_theorem_law", "distinguishing_axiom_law"), ("distinguishing_theorem_law", "distinguishing_law"), ("distinguishing_theorem_law", "law_rule")]

CODE2 = r'''
import contextlib, io, json, sys
sys.path.insert(0, "cscl/bootstrap/type_checker")
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    import type_checker as tc
    try:
        T, O, Dm = tc.build(); crashed = None
    except Exception as e:
        T = None; crashed = repr(e)[:300]
isa = {}
if T is not None:
    for a, b in json.loads(sys.argv[2]):
        try: isa[a + "<" + b] = bool(T.is_a("syntax." + a, "syntax." + b)) if ("syntax." + a) in T.N else None
        except Exception as e: isa[a + "<" + b] = "例外 " + repr(e)[:80]
json.dump({"errors": list(tc.errors), "crashed": crashed, "isa": isa}, open(sys.argv[1], "w"), ensure_ascii=False)
'''

def go(j):
    key, nodes, kinds, world, ind = j
    d = lib.make_copy(key, syntax_edit=lib.syntax_with_nodes(True, nodes, kinds), checker_edit=patch.patch_checker)
    lawtext = None
    if ind:
        i, f = ind
        lawtext = lib.law_file([], i, f)
    (d / "dax.yaml").write_text(daxlib.domain_text(world), encoding="utf-8")
    extra = ""
    if lawtext: (d / "daxlaw.yaml").write_text(lawtext, encoding="utf-8"); extra = "  - daxlaw.yaml\n"
    (d / "cfg.yaml").write_text(lib.CFG.format(extra=extra), encoding="utf-8")
    p = subprocess.run([sys.executable, "-I", "-c", CODE2, "out.json", json.dumps(PAIRS)], cwd=d, env=dict(os.environ, CSCL_CONFIG="cfg.yaml"), capture_output=True, text=True)
    out = d / "out.json"
    if not out.exists(): r = dict(n_errors=-1, crashed=(p.stderr or p.stdout)[-400:], errors=[], by_law={}, isa={})
    else:
        e = json.loads(out.read_text(encoding="utf-8")); by = {}
        for x in e["errors"]:
            m = re.search(r"法則 (\w+)", x); k = m.group(1) if m else "その他"; by[k] = by.get(k, 0) + 1
        r = dict(n_errors=len(e["errors"]), crashed=e["crashed"], errors=e["errors"], by_law=by, isa=e["isa"])
    r["variant"] = key
    print(key, r["n_errors"], r["by_law"] if r["n_errors"] >= 0 else r["crashed"], flush=True)
    return key, r

def jobs():
    J = []
    ind, f = lib.dax_unique_law("distinguishing_axiom_law")
    for v in ("S0", "S1"):
        J.append((f"{v}/W0", VARIANTS[v], KINDS[v], "W0", None))
        J.append((f"{v}_ind/W0", VARIANTS[v], KINDS[v], "W0", (ind, f)))
        J.append((f"{v}_ind/W1", VARIANTS[v], KINDS[v], "W1", (ind, f)))
        J.append((f"{v}_P1/W0", VARIANTS[v] + P1, KINDS[v] + ["distinguishing_law", "distinguishing_theorem_law"], "W0", None))
        J.append((f"{v}_P2/W0", VARIANTS[v] + P2, KINDS[v] + ["distinguishing_theorem_law"], "W0", None))
        J.append((f"{v}_P3/W0", VARIANTS[v] + P3, KINDS[v] + ["distinguishing_law", "distinguishing_theorem_law"], "W0", None))
    return J

if __name__ == "__main__":
    (lib.HERE / "results").mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as ex: res = dict(ex.map(go, jobs()))
    (lib.HERE / "results" / "summary_a.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
