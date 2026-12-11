"""実験AW。使い方: python3 -I experiments/aw_distinction_from_axioms/run.py
結果は results/summary.json。判定はしない。"""
import collections, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
Tc, O, Dm, _ = T.check_all()
V = T.variables(O)
rules = T.law_rules(O)

# ---- 1. 法則の census: 各法則が読む関係の族（複数に入りうる）----
FAMILY = {
    "構造の類": lambda r: r == "sig_class" or r.startswith("sc_"),
    "含意": lambda r: r == "r_entail",
    "継承の鎖": lambda r: r in ("r_ancestor", "r_parent", "r_below", "extends"),
    "軸": lambda r: r in ("axis", "at", "value", "source"),
    "種類": lambda r: r in ("r_kind", "r_kdep", "r_kpart", "r_kind_up", "r_ind_kind", "is"),
    "自分で足した式": lambda r: r in ("r_own", "r_acc", "r_limit"),
}
census = {f: [] for f in FAMILY}; census["定数を持つ"] = []; census["定数を持たない"] = []; reads_of = {}
for lid, l in rules:
    atoms = list(l.get("assume") or []) + list(l.get("require") or []) + list(l.get("derive") or [])
    rels, consts = set(), set()
    for a in atoms:
        neg, rel, args = T.atom(a)
        rels.add(rel)
        for x in args:
            if isinstance(x, str) and x not in V: consts.add(x)
    reads_of[lid] = sorted(rels)
    for f, p in FAMILY.items():
        if any(p(r) for r in rels): census[f].append(lid)
    (census["定数を持つ"] if consts else census["定数を持たない"]).append(lid)

# ---- 2. 候補の法則の集合を、実験AC・AI・AL の変種に当てる ----
ALPHA = {"one_structure", "single", "monotone"}
BETA = ALPHA | {"one_name", "specific", "at_axis", "narrow_from", "narrow_to"}
def show(ref, path): return subprocess.run(["git", "show", f"{ref}:{path}"], capture_output=True, text=True, check=True).stdout
variants = []
d = json.loads(show("origin/exp/ac-axis-as-concept", "experiments/ac_axis_as_concept/results/summary.json"))
for k, v in d["P1"].items(): variants.append(("AC", k, v["by_law"]))
d = json.loads(show("origin/exp/ai-axis-node-existing-syntax", "experiments/ai_axis_node_existing_syntax/results/summary.json"))
for k, v in d["variants"].items(): variants.append(("AI", k, v["result"]["by_law"]))
d = json.loads(show("origin/exp/al-axis-detection-grid", "experiments/al_axis_detection_grid/results/al2.json"))
for i, r in enumerate(d["rows"]):
    variants.append(("AL2", f"{i}:{r['arm']}:{'+'.join(r['edits']) or '空'}", {k.replace("法則 ", ""): v for k, v in r["new_violations"].items()}))
def verdict(by_law, S):
    hit = sorted(set(by_law) & S)
    other = sorted(set(by_law) - BETA)
    return dict(rejected=bool(hit), by=hit, other_only=bool(by_law) and not (set(by_law) & BETA), other=other)
rows = []
for src, name, by_law in variants:
    rows.append(dict(src=src, name=name, by_law=by_law, alpha=verdict(by_law, ALPHA), beta=verdict(by_law, BETA)))
summ = collections.defaultdict(lambda: collections.Counter())
for r in rows:
    s = summ[r["src"]]; s["variants"] += 1
    s["no_violation"] += (not r["by_law"])
    s["alpha_rejects"] += r["alpha"]["rejected"]; s["beta_rejects"] += r["beta"]["rejected"]
    s["beta_only_over_alpha"] += (r["beta"]["rejected"] and not r["alpha"]["rejected"])
    s["only_other_laws"] += r["beta"]["other_only"]

out = {"laws": len(rules), "census": {f: dict(n=len(v), names=sorted(v) if len(v) <= 40 else sorted(v)[:40]) for f, v in census.items()},
       "alpha": sorted(ALPHA), "beta": sorted(BETA), "summary": {k: dict(v) for k, v in summ.items()}, "rows": rows}
os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
json.dump(out, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
print(out["laws"], {f: v["n"] for f, v in out["census"].items()}, out["summary"])
