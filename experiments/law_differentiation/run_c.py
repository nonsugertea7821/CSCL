"""手順 C・D・E（案2: 型を宣言する構文から、規則を導く）。使い方: python3 -I experiments/law_differentiation/run_c.py → results/summary_c.json。判定はしない。"""
import json, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib, daxlib
from lib import *

def vars_decl(n):   # ontology.yaml の変数は var1〜var5。var6〜var{n} を、法則のファイルで宣言する
    return [f"  var{i}: {{is: variable, display: 変数{i}}}" for i in range(6, n + 1)]

def law_file2(nodes, individuals, facts, nvars=16):
    out = ["domain: daxlaw", ""]
    if nodes: out += ["nodes:"] + nodes + [""]
    out += ["individuals:", "  daxlaw: {is: domain, display: 法則}"] + vars_decl(nvars) + individuals + ["", "facts:", "  - {is: v_use, from: daxlaw, to: syntax}", "  - {is: v_presume, from: daxlaw, to: closed_world}"] + facts
    return "\n".join(out) + "\n"

def A(rel, x, y, **kw):
    extra = "".join(f", {k}: {v}" for k, v in kw.items())
    return f"{{is: {rel}, from: {x}, to: {y}{extra}}}"

# ---- 手順 C: 規則の前提の関係の位置に、変数を書く
def case_c():
    ind = ["  c_relvar: {is: law_rule, display: 関係の位置に変数を書いた規則}"]
    f = rule("c_relvar", [A("var9", "var1", "var2")], [SAME])
    return None, law_file2([], ind, f), "W0", None

# ---- 手順 D: 宣言の事実と、宣言を読む一般の規則
NODES_D = ["  v_key_by: {display: 区別の根拠にする, extends: occurrent, from: continuant, to: any, holds: [{is: refer, from: from, to: to}, {is: depend, from: to, to: from}]}"]   # v_measure と同じ形で、depend の向きを逆にする（v_refer と式が同じだと one_structure が止める）
def fact_atoms(f, v, x, k): return [A("fact_verb", f, v), A("fact_from", f, x), A("fact_to", f, k)]
def law_d1():
    ind = ["  gen_key1: {is: law_rule, display: 宣言した動詞の先が同じ2つは、同じ名前で書く（動詞1つ）}"]
    pre = fact_atoms("var13", "daxlaw.v_key_by", "var9", "var10") + fact_atoms("var6", "var10", "var1", "var3") + fact_atoms("var7", "var10", "var2", "var3")
    return ind, rule("gen_key1", pre, [SAME])
def law_d2():
    ind = ["  gen_key2: {is: law_rule, display: 宣言した2つの動詞の先がともに同じ2つは、同じ名前で書く（動詞2つ）}"]
    pre = fact_atoms("var13", "daxlaw.v_key_by", "var9", "var10") + fact_atoms("var14", "daxlaw.v_key_by", "var9", "var11") + [A("same", "var10", "var11", neg="true")]
    pre += fact_atoms("var6", "var10", "var1", "var3") + fact_atoms("var7", "var10", "var2", "var3")
    pre += fact_atoms("var8", "var11", "var1", "var4") + fact_atoms("var12", "var11", "var2", "var4")
    return ind, rule("gen_key2", pre, [SAME])
def case_d(which, verbs, world):
    ind, f = (law_d1 if which == "d1" else law_d2)()
    dom_ind = ["  dkey: {is: magnitude, display: 区別の宣言}"]
    dom_f = [f"  - {{is: v_key_by, from: dkey, to: {v}}}" for v in verbs] + ["  - {is: v_use, from: dax, to: daxlaw}"]   # 宣言の動詞 v_key_by は daxlaw にある
    return NODES_D, law_file2(NODES_D, ind, f), world, (dom_ind, dom_f)

def go(j):
    key, (_, lawtext, w, dom_extra) = j
    d = lib.make_copy(key.replace("/", "_"))
    dom = daxlib.domain_text(w)
    if dom_extra:
        i, fs = dom_extra
        dom = dom.replace("\nfacts:\n", "\n" + "\n".join(i) + "\n\nfacts:\n", 1).rstrip("\n") + "\n" + "\n".join(fs) + "\n"
    (d / "dax.yaml").write_text(dom, encoding="utf-8")
    (d / "daxlaw.yaml").write_text(lawtext, encoding="utf-8")
    (d / "cfg.yaml").write_text(CFG.format(extra="  - daxlaw.yaml\n"), encoding="utf-8")
    out = d / "out.json"
    import os, subprocess
    p = subprocess.run([sys.executable, "-I", "-c", daxlib.CODE, "out.json"], cwd=d, env=dict(os.environ, CSCL_CONFIG="cfg.yaml"), capture_output=True, text=True)
    if not out.exists(): r = dict(n_errors=-1, crashed=(p.stderr or p.stdout)[-400:], errors=[], by_law={})
    else:
        import re
        e = json.loads(out.read_text(encoding="utf-8")); by = {}
        for x in e["errors"]:
            m = re.search(r"法則 (\w+)", x); k = m.group(1) if m else "その他"; by[k] = by.get(k, 0) + 1
        r = dict(n_errors=len(e["errors"]), crashed=e["crashed"], errors=e["errors"], by_law=by)
    r["variant"] = key
    print(key, r["n_errors"], r["by_law"] if r["n_errors"] >= 0 else r["crashed"], flush=True)
    return key, r

def jobs():
    J = [("C_relvar/W0", case_c())]
    for w in WORLDS:
        J.append((f"D1_refer/{w}", case_d("d1", ["syntax.v_refer"], w)))
        J.append((f"D2_refer_measure/{w}", case_d("d2", ["syntax.v_refer", "syntax.v_measure"], w)))
    J.append(("D0_nodecl/W1", case_d("d2", [], "W1")))   # 宣言を置かない
    return J

if __name__ == "__main__":
    (lib.HERE / "results").mkdir(exist_ok=True)
    with ThreadPoolExecutor(4) as ex: res = dict(ex.map(go, jobs()))
    (lib.HERE / "results" / "summary_c.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
