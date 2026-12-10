import collections, contextlib, copy, io, json, multiprocessing as mp, random, re, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
import os; os.chdir(ROOT)
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as T
    Tc, O, Dm, _ = T.check_all()
N0 = copy.deepcopy(Tc.N)
NMUT = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
OPS = ["add_node", "del_mod", "change_extends", "dup_node", "dup_display", "change_end", "add_mod", "del_node"]


def mutate(seed):
    rng = random.Random(seed)
    N = copy.deepcopy(N0)
    ids = sorted(N)
    verbs = [k for k in ids if "from" in N[k] and "to" in N[k]]
    mods = [m for k in ids for m in (N[k].get("mod") or []) if isinstance(m, dict)]
    op = rng.choice(OPS)
    desc = {"op": op}
    if op == "add_node":
        nid = f"zz.m{seed}"
        n = {"display": f"変異{seed}", "extends": rng.choice(ids)}
        if mods and rng.random() < 0.8:
            n["mod"] = [copy.deepcopy(rng.choice(mods)) for _ in range(rng.randint(1, 2))]
        N[nid] = n; desc.update(id=nid, extends=n["extends"], mod=len(n.get("mod", [])))
    elif op == "del_mod":
        c = [k for k in ids if N[k].get("mod")]
        k = rng.choice(c); i = rng.randrange(len(N[k]["mod"])); N[k]["mod"].pop(i)
        if not N[k]["mod"]: del N[k]["mod"]
        desc.update(node=k, index=i)
    elif op == "change_extends":
        c = [k for k in ids if "extends" in N[k]]
        k = rng.choice(c); p = rng.choice([x for x in ids if x != k]); N[k]["extends"] = p; desc.update(node=k, parent=p)
    elif op in ("dup_node", "dup_display"):
        k = rng.choice(ids); nid = f"zz.m{seed}"; n = copy.deepcopy(N[k])
        n["display"] = f"変異{seed}" if op == "dup_node" else N[k]["display"]
        N[nid] = n; desc.update(src=k, id=nid)
    elif op == "change_end":
        k = rng.choice(verbs); pos = rng.choice(["from", "to"]); p = rng.choice(ids); N[k][pos] = p; desc.update(node=k, pos=pos, to=p)
    elif op == "add_mod":
        k = rng.choice(ids); v = rng.choice(verbs); pos = rng.choice(["from", "to"]); w = rng.choice(ids)
        N[k].setdefault("mod", []).append({"of": [v, pos], "with": w}); desc.update(node=k, verb=v, pos=pos, with_=w)
    elif op == "del_node":
        k = rng.choice(ids); del N[k]; desc.update(node=k)
    return N, desc


def work(seed):
    N, desc = mutate(seed)
    try:
        Tc.N = N; T.errors.clear()
        with contextlib.redirect_stdout(io.StringIO()):
            Tc.check_laws()
        laws = collections.Counter(re.match(r"\s*法則 (\w+)", e).group(1) if re.match(r"\s*法則 (\w+)", e) else "other" for e in T.errors)
        return {"seed": seed, **desc, "laws": dict(laws), "crash": None}
    except Exception as ex:
        return {"seed": seed, **desc, "laws": {}, "crash": f"{type(ex).__name__}: {str(ex)[:80]}"}


if __name__ == "__main__":
    t = time.time()
    with mp.get_context("fork").Pool(4) as pool:
        rows = pool.map(work, range(NMUT), chunksize=20)
    all_laws = sorted(set(O["laws"]))
    per = {L: {"violated": 0, "exclusive": 0, "examples": []} for L in all_laws}
    co = collections.defaultdict(collections.Counter)
    for r in rows:
        S = set(r["laws"])
        for L in S:
            per.setdefault(L, {"violated": 0, "exclusive": 0, "examples": []})
            per[L]["violated"] += 1
            for L2 in S: co[L][L2] += 1
        if len(S) == 1:
            L = next(iter(S)); per[L]["exclusive"] += 1
            if len(per[L]["examples"]) < 3: per[L]["examples"].append({k: v for k, v in r.items() if k not in ("laws",)})
    implies = {L: sorted(L2 for L2, c in co[L].items() if L2 != L and c == per[L]["violated"]) for L in co if per[L]["violated"] >= 5}
    out = {"mutations": NMUT, "crash": sum(1 for r in rows if r["crash"]), "clean": sum(1 for r in rows if not r["laws"] and not r["crash"]),
           "by_op": {op: {"n": sum(1 for r in rows if r["op"] == op), "violating": sum(1 for r in rows if r["op"] == op and r["laws"]),
                          "crash": sum(1 for r in rows if r["op"] == op and r["crash"])} for op in OPS},
           "laws": per, "implies_in_sample": implies, "seconds": round(time.time() - t)}
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "summary.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
    (HERE / "results" / "rows.json").write_text(json.dumps(rows, ensure_ascii=False))
    print(json.dumps({k: out[k] for k in ("mutations", "crash", "clean", "by_op", "seconds")}, ensure_ascii=False, indent=1))
    print("laws with exclusive>0:", sum(1 for v in per.values() if v["exclusive"] > 0), "of", len(all_laws))
