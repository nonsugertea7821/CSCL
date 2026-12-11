"""実験B（issue #51）: 概念の axis・val・cmp・at・with が、軸のノード・個体を指す形を、検査器が受け付けるか。
使い方: python3 -I experiments/ax_axis_node_usage/run.py   結果は results/summary.json。判定はしない。"""
import collections, json, os, re, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REL = "experiments/ax_axis_node_usage"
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
FORMS = ["F_axes", "F_node", "F_ind"]
MONEY = "extends: magnitude, mod: {of: [v_measure, from], with: process}"
USES = {   # 使う側: (ノード行, 個体行)
    "U0": ([], []),
    "U1": ([f"  fee: {{display: 円の金額, {MONEY}, axis: ax_yen}}"], []),
    "U2n": ([f"  fee_val: {display: 値つきの金額, extends: magnitude, val: {ax_yen: 150}}"], []),
    "U2i": ([], ["  my_fee: {is: magnitude, display: ある金額, val: {ax_yen: 150}}"]),
    "U3": (["  fee_cmp: {display: 比べる金額, extends: magnitude, cmp: [{axis: ax_yen, a: from, b: to, rel: differ}]}"], []),
    "U4": ([f"  fee_at: {{display: 範囲つきの金額, extends: magnitude, mod: {{of: [v_measure, from], with: process, at: {{ax_yen: 100}}}}}}"], []),
    "U5": (["  fee_with: {display: 円に依存する金額, extends: magnitude, mod: {of: [v_depend, from], with: ax_yen}}"], []),
}
def text(form, use):
    nodes, inds = list(USES[use][0]), list(USES[use][1])
    axes = []
    if form == "F_axes": axes = ["  ax_yen: {display: 円の量, source: any, value: number, extends: amount}"]
    elif form == "F_node": nodes = ["  ax_yen: {display: 円の軸, extends: axis, mod: {of: [v_compose, to], with: number}}"] + nodes
    else: inds = ["  ax_yen: {is: axis, display: 円の軸}"] + inds
    out = ["domain: axnode", ""]
    if axes: out += ["axes:"] + axes + [""]
    if nodes: out += ["nodes:"] + nodes + [""]
    out += ["individuals:", "  axnode: {is: domain, display: 軸の使う側の実験}"] + inds + ["", "facts:",
            "  - {is: v_use, from: axnode, to: syntax}", "  - {is: v_presume, from: axnode, to: closed_world}"]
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
        crashed = repr(e)[:300]
json.dump({"errors": list(tc.errors), "crashed": crashed}, open(sys.argv[1], "w"), ensure_ascii=False)
'''
def law_of(e):
    m = re.search(r"法則 (\w+)", e)
    return m.group(1) if m else "その他"
def run_variant(txt):
    d = HERE / "results" / "tmp"; d.mkdir(exist_ok=True)
    (d / "axnode.yaml").write_text(txt, encoding="utf-8")
    (d / "cfg.yaml").write_text(BASE_CFG.format(include=f"{REL}/results/tmp/axnode.yaml"))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp/cfg.yaml")
    outp = d / "out.json"
    if outp.exists(): outp.unlink()
    p = subprocess.run([sys.executable, "-I", "-c", CODE, f"{REL}/results/tmp/out.json"], cwd=ROOT, env=env, capture_output=True, text=True)
    if not outp.exists(): return dict(ok=False, errors=[], crashed=(p.stderr or p.stdout)[-300:])
    r = json.loads(outp.read_text(encoding="utf-8"))
    return dict(ok=not r["errors"] and not r["crashed"], errors=r["errors"], crashed=r["crashed"])
if __name__ == "__main__":
    res = {}
    for f in FORMS:
        for u in USES:
            r = run_variant(text(f, u)); res[f"{f}|{u}"] = r; print(f, u, r["ok"], len(r["errors"]), flush=True)
    bases = {f: set(res[f"{f}|U0"]["errors"]) for f in FORMS}
    for k, r in res.items():
        f = k.split("|")[0]; base = bases[f]
        new = [e for e in r["errors"] if e not in base]
        r["n_errors"] = len(r["errors"]); r["new_errors"] = len(new)
        r["new_by_law"] = dict(collections.Counter(law_of(e) for e in new)); r["new_head"] = [e[:220] for e in new[:3]]
        del r["errors"]
    (HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
