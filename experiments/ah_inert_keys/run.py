"""実験AH。使い方: python3 -I experiments/ah_inert_keys/run.py"""
import collections, copy, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
Tc, O, Dm, _ = T.check_all()
N0 = Tc.N
res = {}
DROP = ("display", "gloss")
def facts():
    return set((r, tuple(a)) for r, a in Tc.syntax_facts())
def measure(N):
    Tc.N = N
    T.errors.clear()
    out = {}
    try:
        F = facts(); out["facts"] = F
        Tc.check_laws(); out["viol"] = [e[:120] for e in T.errors]
    except Exception as e:
        out["exc"] = repr(e)[:200]
    out["classes"] = len(set(T.sig_classes(N).values()))
    return out
base = measure(N0); BF = base["facts"]
res["base"] = dict(facts=len(BF), viol=len(base["viol"]), classes=base["classes"])
def strip_top(N, k): return {q: {a: v for a, v in n.items() if a != k} for q, n in N.items()}
def strip_mod(N, k):
    out = {}
    for q, n in N.items():
        n = dict(n)
        if isinstance(n.get("mod"), list):
            n["mod"] = [{a: v for a, v in m.items() if a != k} if isinstance(m, dict) else m for m in n["mod"]]
        out[q] = n
    return out
def row(N1, uses):
    m = measure(N1)
    if "exc" in m: return dict(uses=uses, exc=m["exc"])
    d = BF ^ m["facts"]
    dn = {x for x in d if x[0] not in ("sig_class",) and not x[0].startswith("sc_")}   # 追加の測定: 構造の類の反映（sig_class）以外
    return dict(uses=uses, fact_diff=len(d), fact_diff_nonclass=len(dn), rels_nonclass=sorted({r for r, _ in dn}), rels=sorted({r for r, _ in d}), violations=len(m["viol"]),
                viol_laws=sorted({v.split("（")[0] for v in m["viol"]}), class_delta=m["classes"] - base["classes"])
top = collections.Counter(k for n in N0.values() for k in n if k not in DROP)
mods = collections.Counter(k for n in N0.values() for m in (n.get("mod") or []) if isinstance(m, dict) for k in m)
res["top"] = {k: row(strip_top(N0, k), c) for k, c in sorted(top.items())}
res["mod"] = {k: row(strip_mod(N0, k), c) for k, c in sorted(mods.items())}
# 対照: 実験AD の鍵を3ノードに足す
ctrl = copy.deepcopy(N0); qs = sorted(q for q in ctrl if "axis" in q or q.startswith("syntax."))[:3]
for q in qs: ctrl[q] = dict(ctrl[q], unit="x", kind="y", convert={"to": qs[0], "ratio": 1})
Tc.N = ctrl; T.errors.clear(); Fc = facts(); Tc.check_laws()
res["control"] = dict(nodes=qs, fact_diff=len(BF ^ Fc), fact_diff_nonclass=len({x for x in BF ^ Fc if x[0] != "sig_class" and not x[0].startswith("sc_")}), rels=sorted({r for r, _ in BF ^ Fc}), violations=len(T.errors), class_delta=len(set(T.sig_classes(ctrl).values())) - base["classes"])
Tc.N = N0
def cat(r):
    if "exc" in r: return "例外"
    return "不活性" if r["fact_diff"] == 0 else ("反映は変わる・違反なし" if r["violations"] == 0 else "違反が出る")
def cat2(r):
    if "exc" in r: return "例外"
    if r["fact_diff_nonclass"] == 0 and r["violations"] == 0: return "構造の類だけが読む（または不活性）"
    if r["fact_diff_nonclass"] == 0: return "構造の類以外の反映は変わらない・違反が出る"
    return "構造の類以外の反映も変わる" + ("・違反が出る" if r["violations"] else "・違反なし")
res["categories2"] = {"top": {k: cat2(r) for k, r in res["top"].items()}, "mod": {k: cat2(r) for k, r in res["mod"].items()}}
res["categories"] = {"top": {k: cat(r) for k, r in res["top"].items()}, "mod": {k: cat(r) for k, r in res["mod"].items()}}
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
for part in ("top", "mod"):
    for k, r in res[part].items(): print(part, k, r["uses"], res["categories2"][part][k], r.get("fact_diff"), r.get("fact_diff_nonclass"), r.get("rels_nonclass"), r.get("violations"), r.get("exc", ""))
print("control", res["control"])
