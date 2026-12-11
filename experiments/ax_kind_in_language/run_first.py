"""実験AX（issue #50）: 軸と kind の関係・換算の関係を、既存の構文だけで事実として書けるか。
使い方: python3 -I experiments/ax_kind_in_language/run.py   結果は results/summary.json。判定はしない。"""
import collections, itertools, json, os, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REL = "experiments/ax_kind_in_language"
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
# 軸（実験AD と同じ）。kind と換算（実験AD の V2・V3 の表）。換算の比は例（固定）。
AXES = ["yen", "dollar", "euro", "sai", "cm", "people", "days", "hours"]
DISPLAY = {"yen": "円", "dollar": "ドル", "euro": "ユーロ", "sai": "歳", "cm": "センチ", "people": "人", "days": "日", "hours": "時間"}
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
KINDS = ["money", "age", "length", "persons", "duration"]
KDISPLAY = {"money": "金額", "age": "年齢", "length": "長さ", "persons": "人数", "duration": "時間の長さ"}
CONV = {"dollar": ("yen", 150), "euro": ("yen", 160), "days": ("hours", 24)}
KIND_VERBS = ["v_refer", "v_depend", "v_compose", "v_measure", "v_express", "v_level", "v_involve"]
CONV_VERBS = ["v_depend", "v_express", "v_compose"]
FORMS = ["axes", "node", "individual"]

def ident(form, a): return a if form == "axes" else f"ax_{a}"

def element_defs(form):
    """軸の要素の定義（nodes / individuals / axes の節に入る行）。"""
    nodes, inds, axes = [], [], []
    if form == "axes":
        for a in AXES:
            ext = "" if a == "amount" else ", extends: amount"
            axes.append(f"  {a}: {{display: {DISPLAY[a]}の量, source: any, value: number{ext}}}")
    elif form == "node":
        for a in AXES:
            nodes.append(f"  ax_{a}: {{display: {DISPLAY[a]}の軸, extends: axis, mod: {{of: [v_compose, to], with: number}}}}")
    else:
        for a in AXES:
            inds.append(f"  ax_{a}: {{is: axis, display: {DISPLAY[a]}の軸}}")
    return nodes, inds, axes

def kind_defs():
    nodes = ["  quantity_kind: {display: 量の種類, extends: quality, mod: {of: [v_level, from]}}",
             "  conversion_rate: {display: 換算の比, extends: quality, mod: {of: [v_express, from]}}"]
    inds = [f"  k_{k}: {{is: quantity_kind, display: {KDISPLAY[k]}}}" for k in KINDS]
    return nodes, inds

def domain_text(form, kind_verb=None, conv_verb=None, conv_mode=None):
    nodes, inds, axes = element_defs(form)
    kn, ki = kind_defs() if (kind_verb or conv_verb) else ([], [])
    facts = ["  - {is: v_use, from: axkind, to: syntax}", "  - {is: v_presume, from: axkind, to: closed_world}"]
    if kind_verb:
        for a in AXES:
            facts.append(f"  - {{is: {kind_verb}, from: {ident(form, a)}, to: k_{KIND[a]}}}")
    if conv_verb:
        for a, (b, r) in CONV.items():
            if conv_mode == "direct":
                facts.append(f"  - {{is: {conv_verb}, from: {ident(form, a)}, to: {ident(form, b)}}}")
            else:   # via: 換算の比の個体（val に比）を、2つの軸の要素の間に置く
                cid = f"conv_{a}_{b}"; ki = ki + [f"  {cid}: {{is: conversion_rate, display: 換算, val: {{amount: {r}}}}}"]
                facts.append(f"  - {{is: {conv_verb}, from: {ident(form, a)}, to: {cid}}}")
                facts.append(f"  - {{is: {conv_verb}, from: {cid}, to: {ident(form, b)}}}")
    out = ["domain: axkind", ""]
    if axes: out += ["axes:"] + axes + [""]
    if nodes or kn: out += ["nodes:"] + nodes + kn + [""]
    out += ["individuals:", "  axkind: {is: domain, display: 軸と kind の関係の実験}"] + inds + ki + ["", "facts:"] + facts
    return "\n".join(out) + "\n"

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
out = {"errors": list(tc.errors), "crashed": crashed, "axis_fact_rows": 0, "classes": []}
if T is not None:
    rows = T.syntax_facts()
    out["axis_fact_rows"] = sum(1 for r in rows if any(isinstance(x, str) and (x.startswith("ax_") or x.startswith("conv_") or x.startswith("k_")) for x in (r[1] if isinstance(r, tuple) and len(r) == 2 and isinstance(r[1], tuple) else r)))
    cls = tc.sig_classes(T.N); g = collections.defaultdict(list)
    for q, c in cls.items():
        if "ax_" in q: g[c].append(q)
    out["classes"] = sorted(sorted(v) for v in g.values() if len(v) > 1)
json.dump(out, open(sys.argv[1], "w"), ensure_ascii=False)
'''

def run_variant(name, text):
    d = HERE / "results" / "tmp"; d.mkdir(exist_ok=True)
    (d / "axkind.yaml").write_text(text, encoding="utf-8")
    (d / "cfg.yaml").write_text(BASE_CFG.format(include=f"{REL}/results/tmp/axkind.yaml"))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp/cfg.yaml")
    outp = d / "out.json"
    if outp.exists(): outp.unlink()
    p = subprocess.run([sys.executable, "-I", "-c", CODE, f"{REL}/results/tmp/out.json"], cwd=ROOT, env=env, capture_output=True, text=True)
    if not outp.exists(): return dict(name=name, ok=False, n_errors=-1, crashed=(p.stderr or p.stdout)[-300:], errors=[])
    r = json.loads(outp.read_text(encoding="utf-8"))
    return dict(name=name, ok=not r["errors"] and not r["crashed"], n_errors=len(r["errors"]), crashed=r["crashed"], errors=r["errors"],
                axis_fact_rows=r["axis_fact_rows"], same_class_axes=r["classes"])

def law_of(e):
    import re
    m = re.search(r"法則 (\w+)", e)
    return m.group(1) if m else "その他"

if __name__ == "__main__":
    res = {"B0": {}, "kind": {}, "conv": {}}
    for f in FORMS:
        res["B0"][f] = run_variant(f"B0 {f}", domain_text(f)); print("B0", f, res["B0"][f]["ok"], res["B0"][f]["n_errors"], flush=True)
    for f, v in itertools.product(FORMS, KIND_VERBS):
        res["kind"][f"{f}|{v}"] = run_variant(f"kind {f} {v}", domain_text(f, kind_verb=v)); r = res["kind"][f"{f}|{v}"]; print("kind", f, v, r["ok"], r["n_errors"], flush=True)
    for f, v, m in itertools.product(["node", "individual"], CONV_VERBS, ["direct", "via"]):
        res["conv"][f"{f}|{v}|{m}"] = run_variant(f"conv {f} {v} {m}", domain_text(f, kind_verb="v_refer", conv_verb=v, conv_mode=m))
        r = res["conv"][f"{f}|{v}|{m}"]; print("conv", f, v, m, r["ok"], r["n_errors"], flush=True)
    # ベースライン（同じ形の B0）との差: 新しく出た誤りの数と法則
    for grp in ("kind", "conv"):
        for k, r in res[grp].items():
            base = set(res["B0"][k.split("|")[0]]["errors"])
            new = [e for e in r["errors"] if e not in base]
            r["new_errors"] = len(new); r["new_by_law"] = dict(collections.Counter(law_of(e) for e in new)); r["new_head"] = [e[:200] for e in new[:3]]
    for r in [x for g in res.values() for x in g.values()]:
        r["by_law"] = dict(collections.Counter(law_of(e) for e in r["errors"])); r["head"] = [e[:200] for e in r["errors"][:3]]; del r["errors"]
    (HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
