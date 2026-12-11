"""事後の補足（事前登録にない）。census は直接読む関係だけを数えた。ここでは、規則の頭（derive）の関係を、その規則の前提（assume）の関係に結んで、
推移的に読む関係を求める。run.py の census と同じ族。使い方: python3 -I experiments/aw_distinction_from_axioms/census_transitive.py"""
import collections, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
Tc, O, Dm, _ = T.check_all(); rules = T.law_rules(O)
FAMILY = {
    "構造の類": lambda r: r == "sig_class" or r.startswith("sc_"),
    "含意": lambda r: r == "r_entail",
    "継承の鎖": lambda r: r in ("r_ancestor", "r_parent", "r_below", "extends"),
    "軸": lambda r: r in ("axis", "at", "value", "source"),
    "種類": lambda r: r in ("r_kind", "r_kdep", "r_kpart", "r_kind_up", "r_ind_kind", "is"),
}
dep = collections.defaultdict(set)      # 頭の関係 → 前提の関係
for lid, l in rules:
    heads = {T.atom(f)[1] for f in (l.get("derive") or [])}
    body = {T.atom(a)[1] for k in ("assume", "require") for a in (l.get(k) or [])}
    for h in heads: dep[h] |= body
def closure(rels):
    seen, stack = set(), list(rels)
    while stack:
        r = stack.pop()
        if r in seen: continue
        seen.add(r); stack.extend(dep.get(r, ()))
    return seen
out = {"laws": {}, "family_counts": collections.Counter()}
for lid, l in rules:
    direct = {T.atom(a)[1] for k in ("assume", "require", "derive") for a in (l.get(k) or [])}
    cl = closure(direct)
    fams = sorted(f for f, p in FAMILY.items() if any(p(r) for r in cl))
    out["laws"][lid] = fams
    for f in fams: out["family_counts"][f] += 1
cand = ["one_structure", "single", "monotone", "one_name", "specific", "at_axis", "narrow_from", "narrow_to"]
out["candidates"] = {k: out["laws"][k] for k in cand}
out["family_counts"] = dict(out["family_counts"]); out["none"] = sum(1 for v in out["laws"].values() if not v)
json.dump(out, open(os.path.join(HERE, "results", "census_transitive.json"), "w"), ensure_ascii=False, indent=1)
print(out["family_counts"], out["none"]); print(out["candidates"])
