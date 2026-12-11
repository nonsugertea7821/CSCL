"""#146 の run.py の複製（世界 W0〜W4 と法則 LA〜LE の書き方を、そのまま使う。#154・#155 の手順で import する。複製元: exp/ax-distinction-axiom の experiments/ax_distinction_axiom/run.py）
実験（issue #146）: 区別する公理 D(A, Σ) を、既存の構文で書いたとき、型検査器が何を受け付けるか。
使い方: python3 -I experiments/ax_distinction_axiom/run.py   結果は results/summary.json。判定はしない。"""
import itertools, json, os, re, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REL = "experiments/law_differentiation"
BASE_CFG = """root: cscl/library/signature/signature.yaml
library:
{extra}  - cscl/library/ontology/*.yaml
  - cscl/library/syntax/*.yaml
  - cscl/library/runtime/*.yaml
  - cscl/library/std/*.yaml
  - cscl/library/ja_basic/*.yaml
  - cscl/library/en_basic/*.yaml
include: [{include}]
exclude: []
runs: []
checkers: {{}}
"""
# 軸の要素: (識別子, 表示, 次元, 換算の比の個体名 or None)
W0 = [("yen", "円", "money", "r1"), ("dollar", "ドル", "money", "r150"), ("euro", "ユーロ", "money", "r160"),
      ("pound", "ポンド", "money", "r190"), ("sai", "歳", "age", "r1"), ("cm", "センチ", "length", "r1"),
      ("meter", "メートル", "length", "r100"), ("people", "人", "persons", "r1"), ("hours", "時間", "duration", "r1"),
      ("days", "日", "duration", "r24")]
WORLDS = {
    "W0": W0,
    "W1": W0 + [("yen2", "円2", "money", "r1")],
    "W2": W0 + [("yen2", "円2", "money", None)],
    "W3": W0 + [("yen2", "円2", "money", "r1b")],
    "W4": W0 + [("yen2", "円2", "currency", "r1")],
}
KDISPLAY = {"money": "金額", "age": "年齢", "length": "長さ", "persons": "人数", "duration": "時間の長さ", "currency": "通貨"}

def rule(law, assumes, requires=(), derives=()):
    L = []
    for a in [b for x in assumes for b in (x if isinstance(x, list) else [x])]: L.append(f"  - {{is: v_assume, from: {law}, to: {a}}}")
    for a in derives: L.append(f"  - {{is: v_derive, from: {law}, to: {a}}}")
    for a in requires: L.append(f"  - {{is: v_require, from: {law}, to: {a}}}")
    return L

def _triple(verb, f, x, y):
    # 型検査器は、領域の事実を fact_verb・fact_from・fact_to の3つの関係の文として読む（syntax_facts）。
    return [f"{{is: fact_verb, from: {f}, to: {verb}}}", f"{{is: fact_from, from: {f}, to: {x}}}", f"{{is: fact_to, from: {f}, to: {y}}}"]
KIND = lambda x, k, f: _triple("syntax.v_refer", f, x, k)
SCALE = lambda x, s, f: _triple("syntax.v_measure", f, x, s)
SAME = "{is: same, from: var1, to: var2}"

def laws_text(name):
    """公理の書き方 LA〜LD。戻り値: (nodes の行, individuals の行, facts の行)"""
    if name == "L0": return [], [], []
    if name == "LA":
        ind = ["  dax_kind: {is: law_rule, display: 次元が同じ2つは、同じ名前で書く}"]
        f = rule("dax_kind", [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6")], [SAME])
        return [], ind, f
    if name == "LB":
        ind = ["  dax_ks: {is: law_rule, display: 次元と換算の比が同じ2つは、同じ名前で書く}"]
        f = rule("dax_ks", [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6"), SCALE("var1", "var4", "var7"), SCALE("var2", "var4", "var8")], [SAME])
        return [], ind, f
    if name == "LC":
        ind = ["  r_same_kind_axis: {is: law_relation, display: 次元が同じ軸の要素の組}",
               "  dax_kind_rel: {is: law_rule, display: 次元が同じ2つの組を導く}",
               "  dax_scale: {is: law_rule, display: 次元が同じ2つのうち、換算の比が同じものは、同じ名前で書く}"]
        f = rule("dax_kind_rel", [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6")], [], ["{is: r_same_kind_axis, from: var1, to: var2}"])
        f += rule("dax_scale", ["{is: r_same_kind_axis, from: var1, to: var2}", SCALE("var1", "var4", "var7"), SCALE("var2", "var4", "var8")], [SAME])
        return [], ind, f
    if name == "LD":
        nodes = ["  distinguishing_law: {display: 区別する公理, extends: law_rule}",
                 "  axis_distinguishing_law: {display: 軸を区別する公理, extends: distinguishing_law, mod: {of: [v_assume, from], with: premise}}"]
        ind = ["  dax_ks_d: {is: axis_distinguishing_law, display: 次元と換算の比が同じ2つは、同じ名前で書く}"]
        f = rule("dax_ks_d", [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6"), SCALE("var1", "var4", "var7"), SCALE("var2", "var4", "var8")], [SAME])
        return nodes, ind, f
    if name == "LD2":   # LD の誤り（式がない、monotone）を避けるため、親の概念にも mod を持たせる
        nodes = ["  distinguishing_law: {display: 区別する公理, extends: law_rule, mod: {of: [v_assume, from], with: premise}}",
                 "  axis_distinguishing_law: {display: 軸を区別する公理, extends: distinguishing_law, mod: {of: [v_require, from], with: premise}}"]
        ind = ["  dax_ks_d: {is: axis_distinguishing_law, display: 次元と換算の比が同じ2つは、同じ名前で書く}"]
        f = rule("dax_ks_d", [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6"), SCALE("var1", "var4", "var7"), SCALE("var2", "var4", "var8")], [SAME])
        return nodes, ind, f
    if name == "LE":   # 導いた関係で書く（変数 var1〜var5 の中で足りる）
        ind = ["  r_kind_of: {is: law_relation, display: 軸の要素の次元}", "  r_scale_of: {is: law_relation, display: 軸の要素の、基準の単位への換算の比}",
               "  dax_kind_of: {is: law_rule, display: 次元の事実から、軸の要素の次元を導く}",
               "  dax_scale_of: {is: law_rule, display: 換算の事実から、軸の要素の換算の比を導く}",
               "  dax_ks2: {is: law_rule, display: 次元と換算の比が同じ2つは、同じ名前で書く}"]
        f = rule("dax_kind_of", _triple("syntax.v_refer", "var3", "var1", "var2"), [], ["{is: r_kind_of, from: var1, to: var2}"])
        f += rule("dax_scale_of", _triple("syntax.v_measure", "var3", "var1", "var2"), [], ["{is: r_scale_of, from: var1, to: var2}"])
        f += rule("dax_ks2", ["{is: r_kind_of, from: var1, to: var3}", "{is: r_kind_of, from: var2, to: var3}", "{is: r_scale_of, from: var1, to: var4}", "{is: r_scale_of, from: var2, to: var4}"], [SAME])
        return [], ind, f
    raise KeyError(name)

def law_text(law):
    """法則の個体と事実（library の層のファイル。領域のファイルに書いた law_rule は、検査器の法則に入らなかった）"""
    ln, li, lf = laws_text(law)
    out = ["domain: daxlaw", ""]
    if ln: out += ["nodes:"] + ln + [""]
    extra_vars = [f"  var{i}: {{is: variable, display: 変数{i}}}" for i in (6, 7, 8)]   # ontology.yaml の変数は var1〜var5
    out += ["individuals:", "  daxlaw: {is: domain, display: 区別する公理の法則}"] + extra_vars + li + ["", "facts:", "  - {is: v_use, from: daxlaw, to: syntax}"] + lf
    return "\n".join(out) + "\n"

def domain_text(world, law=None):
    ln, li, lf = [], [], []
    ratios = sorted({r for _, _, _, r in WORLDS[world] if r})
    kinds = sorted({k for _, _, k, _ in WORLDS[world]})
    ind = ["  dax: {is: domain, display: 区別する公理の実験}"]
    ind += [f"  ax_{a}: {{is: axis, display: {d}}}" for a, d, _, _ in WORLDS[world]]
    ind += [f"  k_{k}: {{is: magnitude, display: {KDISPLAY[k]}}}" for k in kinds]
    for r in ratios:
        v = int(re.sub(r"\D", "", r.rstrip("b")) or 1)
        ind.append(f"  {r}: {{is: magnitude, display: 比{v}, val: {{amount: {v}}}}}")
    ind += li
    facts = ["  - {is: v_use, from: dax, to: syntax}", "  - {is: v_presume, from: dax, to: closed_world}"]
    for a, _, k, r in WORLDS[world]:
        facts.append(f"  - {{is: v_refer, from: ax_{a}, to: k_{k}}}")
        if r: facts.append(f"  - {{is: v_measure, from: ax_{a}, to: {r}}}")
    facts += lf
    out = ["domain: dax", ""]
    if ln: out += ["nodes:"] + ln + [""]
    out += ["individuals:"] + ind + ["", "facts:"] + facts
    return "\n".join(out) + "\n"

CODE = r'''
import contextlib, io, json, sys
sys.path.insert(0, "cscl/bootstrap/type_checker")
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    import type_checker as tc
    try:
        T, O, Dm = tc.build(); crashed = None
    except Exception as e:
        T = None; crashed = repr(e)[:300]
out = {"errors": list(tc.errors), "crashed": crashed}
json.dump(out, open(sys.argv[1], "w"), ensure_ascii=False)
'''

def run_variant(name, text, lawtext=None):
    d = HERE / "results" / "tmp"; d.mkdir(parents=True, exist_ok=True)
    (d / "dax.yaml").write_text(text, encoding="utf-8")
    extra = ""
    if lawtext:
        (d / "daxlaw.yaml").write_text(lawtext, encoding="utf-8")
        extra = f"  - {REL}/results/tmp/daxlaw.yaml\n"
    (d / "cfg.yaml").write_text(BASE_CFG.format(include=f"{REL}/results/tmp/dax.yaml", extra=extra))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp/cfg.yaml")
    outp = d / "out.json"
    if outp.exists(): outp.unlink()
    p = subprocess.run([sys.executable, "-I", "-c", CODE, f"{REL}/results/tmp/out.json"], cwd=ROOT, env=env, capture_output=True, text=True)
    if not outp.exists(): return dict(name=name, n_errors=-1, crashed=(p.stderr or p.stdout)[-300:], errors=[])
    r = json.loads(outp.read_text(encoding="utf-8"))
    laws = {}
    for e in r["errors"]:
        m = re.search(r"法則 (\w+)", e)
        laws[m.group(1) if m else "その他"] = laws.get(m.group(1) if m else "その他", 0) + 1
    return dict(name=name, n_errors=len(r["errors"]), crashed=r["crashed"], errors=r["errors"], by_law=laws)

if __name__ == "__main__":
    res = {}
    for w, l in itertools.product(WORLDS, ["L0", "LA", "LB", "LC", "LD", "LD2", "LE"]):
        res[f"{w}/{l}"] = run_variant(f"{w}/{l}", domain_text(w), law_text(l) if l != "L0" else None)
        print(w, l, res[f"{w}/{l}"]["n_errors"], res[f"{w}/{l}"]["by_law"] if "by_law" in res[f"{w}/{l}"] else res[f"{w}/{l}"]["crashed"], flush=True)
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
