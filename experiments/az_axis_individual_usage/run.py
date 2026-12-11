"""実験AZ（issue #53）: 軸を個体にした形で、使う側が個体を指せるか、重複・矛盾した事実を検査器が扱うか。
使い方: python3 -I experiments/az_axis_individual_usage/run.py   結果は results/summary.json。判定はしない。"""
import collections, json, os, re, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REL = "experiments/az_axis_individual_usage"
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
# 基準 D0: 実験AX の個体の形（軸 ax_yen・ax_dollar、kind の個体 k_money、換算の比の個体 conv_dollar_yen）。通ることを実験AX で確かめた形。
IND = [
    "  axkind: {is: domain, display: 軸の個体の使う側の実験}",
    "  ax_yen: {is: axis, display: 円の軸}",
    "  ax_dollar: {is: axis, display: ドルの軸}",
    "  k_money: {is: magnitude, display: 金額}",
    "  conv_dollar_yen: {is: magnitude, display: 換算, val: {amount: 150}}",
]
FACTS = [
    "  - {is: v_use, from: axkind, to: syntax}",
    "  - {is: v_presume, from: axkind, to: closed_world}",
    "  - {is: v_refer, from: ax_yen, to: k_money}",
    "  - {is: v_refer, from: ax_dollar, to: k_money}",
    "  - {is: v_depend, from: ax_dollar, to: conv_dollar_yen}",
    "  - {is: v_depend, from: conv_dollar_yen, to: ax_yen}",
]
MONEY = "{extends: magnitude, mod: {of: [v_measure, from], with: process}"
# 変種: (名前, 足すノード, 足す個体, 足す事実)
VARIANTS = [
    ("D0 基準（実験AX の個体の形）", [], [], []),
    ("D1c 対照: 使う側が既存の軸 amount を指す", [f"  fee_ctl: {{display: 対照の金額, {MONEY[1:]}, axis: amount}}"], [], []),
    ("D1 使う側が軸の個体を指す（axis: ax_yen）", [f"  fee_yen: {{display: 円の金額, {MONEY[1:]}, axis: ax_yen}}"], [], []),
    ("D2 使う側が軸の個体を with に書く（mod の with）", ["  fee_dep: {display: 円に依存する金額, extends: magnitude, mod: {of: [v_depend, from], with: ax_yen}}"], [], []),
    ("D3 個体（金額の事例）から、軸の個体への事実", [], ["  my_fee: {is: magnitude, display: ある金額}"], ["  - {is: v_depend, from: my_fee, to: ax_yen}"]),
    ("D4 別名の個体（円と事実がすべて同じ）", [], ["  ax_yen2: {is: axis, display: 円の軸の別名}"], ["  - {is: v_refer, from: ax_yen2, to: k_money}"]),
    ("D5 矛盾する換算（ドル→円に比が2つ）", [], ["  conv_dollar_yen2: {is: magnitude, display: 別の換算, val: {amount: 155}}"],
        ["  - {is: v_depend, from: ax_dollar, to: conv_dollar_yen2}", "  - {is: v_depend, from: conv_dollar_yen2, to: ax_yen}"]),
]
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
out = {"errors": list(tc.errors), "crashed": crashed, "axis_rows": []}
if T is not None:
    rows = T.syntax_facts()
    out["axis_rows"] = [repr(r)[:160] for r in rows if "ax_yen" in repr(r) and ("axis" in repr(r) or "fee" in repr(r) or "my_fee" in repr(r))][:6]
json.dump(out, open(sys.argv[1], "w"), ensure_ascii=False)
'''
def domain_text(nodes, inds, facts):
    out = ["domain: axkind", ""]
    if nodes: out += ["nodes:"] + nodes + [""]
    out += ["individuals:"] + IND + inds + ["", "facts:"] + FACTS + facts
    return "\n".join(out) + "\n"
def run_variant(name, nodes, inds, facts):
    d = HERE / "results" / "tmp"; d.mkdir(exist_ok=True)
    (d / "axkind.yaml").write_text(domain_text(nodes, inds, facts), encoding="utf-8")
    (d / "cfg.yaml").write_text(BASE_CFG.format(include=f"{REL}/results/tmp/axkind.yaml"))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp/cfg.yaml")
    outp = d / "out.json"
    if outp.exists(): outp.unlink()
    p = subprocess.run([sys.executable, "-I", "-c", CODE, f"{REL}/results/tmp/out.json"], cwd=ROOT, env=env, capture_output=True, text=True)
    if not outp.exists(): return dict(ok=False, errors=[], crashed=(p.stderr or p.stdout)[-300:], axis_rows=[])
    r = json.loads(outp.read_text(encoding="utf-8"))
    return dict(ok=not r["errors"] and not r["crashed"], errors=r["errors"], crashed=r["crashed"], axis_rows=r["axis_rows"])
def law_of(e):
    m = re.search(r"法則 (\w+)", e); return m.group(1) if m else "その他"
if __name__ == "__main__":
    res = {}; base = None
    for name, nodes, inds, facts in VARIANTS:
        r = run_variant(name, nodes, inds, facts)
        if base is None: base = set(r["errors"])
        new = [e for e in r["errors"] if e not in base]
        res[name] = dict(ok=r["ok"], n_errors=len(r["errors"]), new_errors=len(new), new_by_law=dict(collections.Counter(law_of(e) for e in new)),
                         new_head=[e[:220] for e in new[:3]], crashed=r["crashed"], axis_rows=r["axis_rows"])
        print(name, r["ok"], len(r["errors"]), len(new), flush=True)
    (HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
