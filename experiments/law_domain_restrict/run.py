"""#162 の実験。使い方: python3 -I experiments/law_domain_restrict/run.py → results/summary.json。判定はしない。"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib, daxlib, patch
from lib import *

COMMON = ["  same_sentence: {display: 同じであることを求める文, extends: required, mod: {of: [v_refer, from], with: same}}"]
NODES = COMMON + [
    "  distinguishing_law: {display: 区別する法則, extends: law_rule, mod: {of: [v_require, from], with: same_sentence}}",
    "  axis_premise: {display: 軸についての前提, extends: premise, mod: {of: [v_refer, from], with: axis}}",
    "  axis_distinguishing_law: {display: 軸を区別する法則, extends: distinguishing_law, mod: {of: [v_assume, from], with: axis_premise}}",
]
NODES_N1 = COMMON + [   # N1: 軸の限定に、既存の概念 axes（refer from axis と同じ中身）を使う（1回目の named_mod_share を見て足した）
    "  distinguishing_law: {display: 区別する法則, extends: law_rule, mod: {of: [v_require, from], with: same_sentence}}",
    "  axis_distinguishing_law: {display: 軸を区別する法則, extends: distinguishing_law, mod: {of: [v_assume, from], with: axes}}",
]
KINDS = ["distinguishing_law", "axis_distinguishing_law"]
PAIRS = [("axis_distinguishing_law", "distinguishing_law"), ("axis_distinguishing_law", "law_rule"), ("distinguishing_law", "axis_distinguishing_law"), ("axis_premise", "premise"), ("axes", "premise")]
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


ISAX = lambda v: "{is: is, from: %s, to: syntax.axis}" % v
def law(kind, restricted, lid):
    pre = [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6"), SCALE("var1", "var4", "var7"), SCALE("var2", "var4", "var8")]
    if restricted: pre += [ISAX("var1"), ISAX("var2")]
    return [f"  {lid}: {{is: {kind}, display: 次元と換算の比が同じ2つは、同じ名前で書く}}"], rule(lid, pre, [SAME])

def world_text(w):
    base = "W1" if w == "W5" else w
    t = daxlib.domain_text(base)
    if w == "W5":
        ind = ["  thing_a: {is: magnitude, display: もの甲}", "  thing_b: {is: magnitude, display: もの乙}"]
        t = t.replace("\nfacts:\n", "\n" + "\n".join(ind) + "\n\nfacts:\n", 1).rstrip("\n")
        for x in ("thing_a", "thing_b"):
            t += f"\n  - {{is: v_refer, from: {x}, to: k_money}}\n  - {{is: v_measure, from: {x}, to: r1}}"
        t += "\n"
    return t

def go(j):
    key, kind, restricted, w = j
    nodes = NODES_N1 if key.startswith('A1') else NODES
    d = lib.make_copy(key.replace("/", "_"), syntax_edit=lib.syntax_with_nodes(True, nodes, KINDS), checker_edit=patch.patch_checker)
    extra = ""
    if kind:
        ind, f = law(kind, restricted, "dax_x")
        (d / "daxlaw.yaml").write_text(lib.law_file([], ind, f), encoding="utf-8"); extra = "  - daxlaw.yaml\n"
    (d / "dax.yaml").write_text(world_text(w), encoding="utf-8")
    (d / "cfg.yaml").write_text(lib.CFG.format(extra=extra), encoding="utf-8")
    p = subprocess.run([sys.executable, "-I", "-c", CODE2, "out.json", json.dumps(PAIRS)], cwd=d, env=dict(os.environ, CSCL_CONFIG="cfg.yaml"), capture_output=True, text=True)
    out = d / "out.json"
    if not out.exists(): r = dict(n_errors=-1, crashed=(p.stderr or p.stdout)[-400:], errors=[], by_law={}, isa={}, pairs=[])
    else:
        e = json.loads(out.read_text(encoding="utf-8")); by = {}; pairs = []
        for x in e["errors"]:
            m = re.search(r"法則 (\w+)", x); k = m.group(1) if m else "その他"; by[k] = by.get(k, 0) + 1
            if k == "dax_x":
                a = re.search(r"var1=(\w+)", x); b = re.search(r"var2=(\w+)", x)
                if a and b: pairs.append([a.group(1), b.group(1)])
        r = dict(n_errors=len(e["errors"]), crashed=e["crashed"], errors=e["errors"], by_law=by, isa=e["isa"], pairs=sorted(pairs))
    r["variant"] = key
    print(key, r["n_errors"], r["by_law"] if r["n_errors"] >= 0 else r["crashed"], flush=True)
    return key, r

def jobs():
    J = [("A0_nodes/W0", None, False, "W0")]
    for w in ["W0", "W1", "W2", "W3", "W4", "W5"]:
        J.append((f"B_LB/{w}", "distinguishing_law", False, w))
        J.append((f"B_LBa/{w}", "distinguishing_law", True, w))
    J.append(("C1_axiomkind_LB/W5", "axis_distinguishing_law", False, "W5"))   # 軸を区別する法則と名乗るが、前提に軸の原子がない
    J.append(("C2_axiomkind_LBa/W5", "axis_distinguishing_law", True, "W5"))   # 概念と規則が対応する
    J += [("A1_nodes/W0", None, False, "W0"), ("A1_LBa/W5", "axis_distinguishing_law", True, "W5"), ("A1_LB/W5", "axis_distinguishing_law", False, "W5")]
    return J

if __name__ == "__main__":
    (lib.HERE / "results").mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as ex: res = dict(ex.map(go, jobs()))
    (lib.HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
