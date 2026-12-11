"""法則（law_rule）の型の census（issue #150）。使い方: python3 -I experiments/law_type_census/count.py"""
import contextlib, io, json, sys, os, collections
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
os.chdir(ROOT)
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc
    T, O, Dm = tc.build()

def short(x): return x.split(".")[-1] if isinstance(x, str) else x
def atoms(fs):
    out = []
    for f in fs:
        if isinstance(f, dict):
            out.append((short(f.get("is")), f.get("from"), f.get("to"), bool(f.get("neg")), json.dumps(f.get("at"), sort_keys=True) if f.get("at") else None))
    return out

res = {"laws": {}, "counts": collections.Counter(), "same_laws": {}, "grammar": {}}
for lid, l in T.O["laws"].items():
    if l["kind"] != "law_rule":
        continue
    A, R, D = atoms(l["assume"]), atoms(l["require"]), atoms(l["derive"])
    if any(a[0] == "same" and not a[3] for a in R): typ = "a_same"
    elif any(a[0] == "r_differ" for a in R): typ = "b_differ"
    elif not R and D: typ = "c_derive"
    else: typ = "d_other"
    res["counts"][typ] += 1
    row = {"type": typ, "n_assume": len(A), "n_require": len(R), "n_derive": len(D), "display": l["display"]}
    if typ == "a_same":
        s = next(a for a in R if a[0] == "same" and not a[3])
        x, y = s[1], s[2]
        sw = lambda v: y if v == x else x if v == y else v
        swapped = {(a[0], sw(a[1]), sw(a[2]), a[3], a[4]) for a in A}
        row["symmetric"] = swapped == set(A)
        row["rels"] = sorted({a[0] for a in A})
        row["requires"] = [(a[0], a[1], a[2], a[3]) for a in R]
        res["same_laws"][lid] = row
        res["counts"]["a_same_symmetric" if row["symmetric"] else "a_same_asymmetric"] += 1
    res["laws"][lid] = row
G = T.G.get("laws") if hasattr(T, "G") else None
below = sorted(n for n in T.N if n != "syntax.laws" and T.is_a(n, "syntax.laws"))
res["grammar"] = {"grammar_laws": G, "below_laws": below, "below_law_rule": sorted(n for n in T.N if n != "syntax.law_rule" and T.is_a(n, "syntax.law_rule"))}
res["counts"] = dict(res["counts"]); res["total_law_rule"] = len(res["laws"])
(HERE / "results").mkdir(exist_ok=True)
(HERE / "results" / "summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1, default=str), encoding="utf-8")
print(res["total_law_rule"], res["counts"]); print(res["grammar"])
for k, v in res["same_laws"].items(): print(k, v["symmetric"], v["rels"], v["requires"], "|", v["display"])
