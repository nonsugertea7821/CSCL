"""実験E（issue #54）: 軸そのものを動詞にする形を、既存の構文で書き、検査器を走らせる。
使い方: python3 -I experiments/ax_axis_as_verb/run.py   結果は results/summary.json。判定はしない。"""
import collections, json, os, re, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REL = "experiments/ax_axis_as_verb"
BASE_CFG = """root: cscl/library/signature/signature.yaml
library:
  - cscl/library/ontology/*.yaml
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
AXES = ["yen", "dollar", "euro", "sai", "cm", "people", "days", "hours"]
DISPLAY = {"yen": "円", "dollar": "ドル", "euro": "ユーロ", "sai": "歳", "cm": "センチ", "people": "人", "days": "日", "hours": "時間"}
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
KINDS = ["money", "age", "length", "persons", "duration"]
KDISPLAY = {"money": "金額", "age": "年齢", "length": "長さ", "persons": "人数", "duration": "時間の長さ"}
HEAD_FACTS = ["  - {is: v_use, from: axverb, to: syntax}", "  - {is: v_presume, from: axverb, to: closed_world}"]
HEAD_IND = ["  axverb: {is: domain, display: 軸を動詞にする実験}"]

def verb(a, to, extends="v_measure", lit=None, name=None, display=None):
    n = name or f"v_ax_{a}"
    d = display or f"{DISPLAY[a]}で量る"
    s = f"  {n}: {{display: {d}, extends: {extends}, from: continuant, to: {to}"
    if lit == "val": s += f", val: {{text: {a if name is None else lit_text(name)}}}"
    if lit == "verbatim": s += f", verbatim: true, val: {{text: {a if name is None else lit_text(name)}}}"
    return s + "}"
def lit_text(name): return name.replace("v_ax_", "")

def kmag_nodes():
    return [f"  kmag_{k}: {{display: {KDISPLAY[k]}の値, extends: magnitude, val: {{text: {k}}}}}" for k in KINDS]
def kind_verbs():
    return [f"  v_kind_{k}: {{display: {KDISPLAY[k]}を量る, extends: v_measure, from: continuant, to: kmag_{k}}}" for k in KINDS]

def text(nodes=(), inds=(), facts=()):
    out = ["domain: axverb", ""]
    if nodes: out += ["nodes:"] + list(nodes) + [""]
    out += ["individuals:"] + HEAD_IND + list(inds) + ["", "facts:"] + HEAD_FACTS + list(facts)
    return "\n".join(out) + "\n"

def v1(): return [verb(a, "magnitude") for a in AXES]
def v2(): return kmag_nodes() + [verb(a, f"kmag_{KIND[a]}") for a in AXES]
def v3(lit): return kmag_nodes() + [verb(a, f"kmag_{KIND[a]}", lit=lit) for a in AXES]
def v4(): return kmag_nodes() + kind_verbs() + [verb(a, f"kmag_{KIND[a]}", extends=f"v_kind_{KIND[a]}", lit="val") for a in AXES]

V = []   # (名前, domain_text)
V.append(("G0 基準（軸なし）", text()))
V.append(("G1 個体の形（対照。実験AX の B0 individual）", text(inds=[f"  ax_{a}: {{is: axis, display: {DISPLAY[a]}の軸}}" for a in AXES])))
V.append(("V1 display だけが違う", text(nodes=v1())))
V.append(("V2 値のノードを kind ごとに分ける", text(nodes=v2())))
V.append(("V3a 軸ごとの名前リテラル（val）", text(nodes=v3("val"))))
V.append(("V3b 軸ごとの名前リテラル（verbatim と val）", text(nodes=v3("verbatim"))))
V.append(("V4 kind の動詞の下に軸の動詞", text(nodes=v4())))
V5a_nodes = v3("val") + ["  fee_yen: {display: 円の金額, extends: magnitude, mod: {of: [v_ax_yen, from]}}"]
V.append(("V5a 使う側のノードが軸の動詞を指す", text(nodes=V5a_nodes)))
V.append(("V5b 個体の事実が軸の動詞を動詞として使う", text(nodes=v3("val"), inds=["  my_fee: {is: magnitude, display: ある金額}", "  my_value: {is: kmag_money, display: ある値}"], facts=["  - {is: v_ax_yen, from: my_fee, to: my_value}"])))
V.append(("V5c 換算の比の個体を軸の動詞の間に置く", text(nodes=v3("val"), inds=["  conv_dollar_yen: {is: magnitude, display: 換算, val: {amount: 150}}"], facts=["  - {is: v_depend, from: v_ax_dollar, to: conv_dollar_yen}", "  - {is: v_depend, from: conv_dollar_yen, to: v_ax_yen}"])))
V.append(("V6 別名（display だけが違う）", text(nodes=v3("val") + [verb("yen", "kmag_money", lit="val", name="v_ax_yen2", display="円で量る（別名）").replace("val: {text: yen2}", "val: {text: yen}")])))
V.append(("V7 本当に新しい軸（gbp）", text(nodes=v3("val") + ["  v_ax_gbp: {display: ポンドで量る, extends: v_measure, from: continuant, to: kmag_money, val: {text: gbp}}"])))
V.append(("V8 名前リテラルを変えた別名（yen2）", text(nodes=v3("val") + ["  v_ax_yen2: {display: 円で量る（別名）, extends: v_measure, from: continuant, to: kmag_money, val: {text: yen2}}"])))

CODE = r'''
import contextlib, io, json, sys, collections
sys.path.insert(0, "cscl/bootstrap/type_checker")
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    import type_checker as tc
    try:
        T, O, Dm = tc.build(); crashed = None
    except Exception as e:
        T = None; crashed = repr(e)[:300]
out = {"errors": list(tc.errors), "crashed": crashed, "classes": []}
if T is not None:
    cls = tc.sig_classes(T.N); g = collections.defaultdict(list)
    for q, c in cls.items():
        if "v_ax_" in q: g[c].append(q)
    out["classes"] = sorted(sorted(v) for v in g.values() if len(v) > 1)
json.dump(out, open(sys.argv[1], "w"), ensure_ascii=False)
'''
def law_of(e):
    m = re.search(r"法則 (\w+)", e)
    return m.group(1) if m else "その他"
def run_variant(name, txt):
    d = HERE / "results" / "tmp"; d.mkdir(exist_ok=True)
    (d / "axverb.yaml").write_text(txt, encoding="utf-8")
    (d / "cfg.yaml").write_text(BASE_CFG.format(include=f"{REL}/results/tmp/axverb.yaml"))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp/cfg.yaml")
    outp = d / "out.json"
    if outp.exists(): outp.unlink()
    p = subprocess.run([sys.executable, "-I", "-c", CODE, f"{REL}/results/tmp/out.json"], cwd=ROOT, env=env, capture_output=True, text=True)
    if not outp.exists(): return dict(name=name, ok=False, errors=[], crashed=(p.stderr or p.stdout)[-300:], same_class=[])
    r = json.loads(outp.read_text(encoding="utf-8"))
    return dict(name=name, ok=not r["errors"] and not r["crashed"], errors=r["errors"], crashed=r["crashed"], same_class=r["classes"])

if __name__ == "__main__":
    res = []
    for name, txt in V:
        r = run_variant(name, txt); res.append(r); print(name, r["ok"], len(r["errors"]), flush=True)
    base = set(res[0]["errors"])
    for r in res:
        new = [e for e in r["errors"] if e not in base]
        r["n_errors"] = len(r["errors"]); r["new_errors"] = len(new)
        r["new_by_law"] = dict(collections.Counter(law_of(e) for e in new)); r["new_head"] = [e[:220] for e in new[:3]]
        del r["errors"]
    (HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
