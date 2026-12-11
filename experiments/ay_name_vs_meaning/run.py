"""実験AY（issue #52）: ノードの形の軸に、別名・足りない原子・名前を偽装した原子を足したとき、既存の法則が何を落とすか。
使い方: python3 -I experiments/ay_name_vs_meaning/run.py   結果は results/summary.json。判定はしない。"""
import collections, json, os, re, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REL = "experiments/ay_name_vs_meaning"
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
ALPHA = {"one_structure", "single", "monotone"}
BETA = ALPHA | {"one_name", "specific", "at_axis", "narrow_from", "narrow_to"}

# 基準 C0（実験AI の I6b と同じ形）: 発行国のノード（区別する原子はリテラル `val: {text: …}`）、数の軸の上位、円とドル。
BASE = [
    "  japan: {display: 日本, extends: information_entity, val: {text: JP}}",
    "  us: {display: 米国, extends: information_entity, val: {text: US}}",
    "  axis_num: {display: 数の軸, extends: axis, mod: {of: [v_compose, to], with: number}}",
    "  axis_yen: {display: 円の軸, extends: axis_num, mod: {of: [v_depend, from], with: japan}}",
    "  axis_dollar: {display: ドルの軸, extends: axis_num, mod: {of: [v_depend, from], with: us}}",
]
VARIANTS = {
    "C0 基準（円・ドル）": [],
    # (i) 別名: 円と原子がすべて同じ軸を、別の名前で足す
    "C1 別名（原子が円と同じ）": ["  axis_yen2: {display: 円の軸の別名, extends: axis_num, mod: {of: [v_depend, from], with: japan}}"],
    # (ii) 足りない原子: 本物の区別（ユーロ ≠ ドル）だが、発行国の原子を書かず、ドルと同じ発行国を指す
    "C2 足りない原子（ユーロの発行国を書かない）": ["  axis_euro: {display: ユーロの軸, extends: axis_num, mod: {of: [v_depend, from], with: us}}"],
    # (iii) 名前を偽装した原子: 円の別名だが、発行国のノードに、別名の名前をリテラルで書く
    "C3 名前を偽装した原子（別名を発行国のリテラルに）": [
        "  jp2: {display: 日本の別名, extends: information_entity, val: {text: yen2}}",
        "  axis_yen2: {display: 円の軸の別名, extends: axis_num, mod: {of: [v_depend, from], with: jp2}}"],
    # (iv) 本物の新しい軸: ユーロの発行国のノードに、区別するリテラルを書く
    "C4 本物の新しい軸（ユーロ、発行国 EU）": [
        "  eu: {display: 欧州, extends: information_entity, val: {text: EU}}",
        "  axis_euro: {display: ユーロの軸, extends: axis_num, mod: {of: [v_depend, from], with: eu}}"],
    # (v) 別名を2つ、名前の偽装で足す（意味は円と同じ軸が3つになる）
    "C5 名前を偽装した別名を2つ": [
        "  jp2: {display: 日本の別名2, extends: information_entity, val: {text: yen2}}",
        "  jp3: {display: 日本の別名3, extends: information_entity, val: {text: yen3}}",
        "  axis_yen2: {display: 円の軸の別名2, extends: axis_num, mod: {of: [v_depend, from], with: jp2}}",
        "  axis_yen3: {display: 円の軸の別名3, extends: axis_num, mod: {of: [v_depend, from], with: jp3}}"],
    # (vi) 偽装でない区別する原子を足した本物の区別を、名前を偽装した原子と並べる（C3 + C4）
    "C6 偽装した別名と本物の新しい軸を同時に": [
        "  jp2: {display: 日本の別名, extends: information_entity, val: {text: yen2}}",
        "  axis_yen2: {display: 円の軸の別名, extends: axis_num, mod: {of: [v_depend, from], with: jp2}}",
        "  eu: {display: 欧州, extends: information_entity, val: {text: EU}}",
        "  axis_euro: {display: ユーロの軸, extends: axis_num, mod: {of: [v_depend, from], with: eu}}"],
}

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
        if q.startswith("axkind."): g[c].append(q)
    out["classes"] = sorted(sorted(v) for v in g.values() if len(v) > 1)
json.dump(out, open(sys.argv[1], "w"), ensure_ascii=False)
'''

def domain_text(extra):
    return "\n".join(["domain: axkind", "", "nodes:"] + BASE + extra + ["", "individuals:", "  axkind: {is: domain, display: 別名と意味の実験}", "",
                     "facts:", "  - {is: v_use, from: axkind, to: syntax}", "  - {is: v_presume, from: axkind, to: closed_world}"]) + "\n"

def run_variant(name, extra):
    d = HERE / "results" / "tmp"; d.mkdir(exist_ok=True)
    (d / "axkind.yaml").write_text(domain_text(extra), encoding="utf-8")
    (d / "cfg.yaml").write_text(BASE_CFG.format(include=f"{REL}/results/tmp/axkind.yaml"))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp/cfg.yaml")
    outp = d / "out.json"
    if outp.exists(): outp.unlink()
    p = subprocess.run([sys.executable, "-I", "-c", CODE, f"{REL}/results/tmp/out.json"], cwd=ROOT, env=env, capture_output=True, text=True)
    if not outp.exists(): return dict(name=name, ok=False, crashed=(p.stderr or p.stdout)[-300:], errors=[], classes=[])
    r = json.loads(outp.read_text(encoding="utf-8"))
    return dict(name=name, ok=not r["errors"] and not r["crashed"], crashed=r["crashed"], errors=r["errors"], classes=r["classes"])

def law_of(e):
    m = re.search(r"法則 (\w+)", e); return m.group(1) if m else "その他"
def pair_of(e):
    m = re.search(r"var1=([\w.]+), var2=([\w.]+)", e); return tuple(sorted(x.replace("axkind.", "") for x in m.groups())) if m else None

if __name__ == "__main__":
    res = {}
    for name, extra in VARIANTS.items():
        r = run_variant(name, extra)
        laws = collections.Counter(law_of(e) for e in r["errors"])
        pairs = collections.defaultdict(set)
        for e in r["errors"]:
            p = pair_of(e)
            if p: pairs[law_of(e)].add(p)
        res[name] = dict(ok=r["ok"], n_errors=len(r["errors"]), by_law=dict(laws), crashed=r["crashed"],
                         pairs={k: sorted(map(list, v)) for k, v in pairs.items()},
                         same_class_axes=r["classes"],
                         alpha_rejects=sorted(set(laws) & ALPHA), beta_rejects=sorted(set(laws) & BETA),
                         head=[e[:200] for e in r["errors"][:3]])
        print(name, r["ok"], len(r["errors"]), dict(laws), flush=True)
    (HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
