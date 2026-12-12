"""個体（F の層）の一意性の要請を全称法則の下に置く案（README.md の手順）。`python3 run.py`。"""
import collections
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "uniform_x"))
sys.path.insert(0, str(HERE.parent / "l_meta_similarity"))
import x as X
import sources as S
from sim import uses


def entities():
    TT, O, V, laws, F0 = S.lib()
    lawids = {n for n, _ in laws}
    inds = sorted(i for i in TT.I if i not in lawids)
    ifacts = sorted({xs[0] for xs in F0.by.get("fact_verb", ())})
    kinds = collections.Counter(TT.I[i] for i in inds)
    return F0, inds, ifacts, kinds


def values(F0, e, r):
    return [tuple(xs[1:]) for xs in F0.by.get(r, ()) if xs[0] == e]


def record(F0, e, rels, extra=None):
    out = []
    for r in rels:
        vs = (extra or {}).get((e, r))
        if vs is None:
            vs = values(F0, e, r)
        out.append((r, tuple(sorted(vs))))
    return tuple(out)


def shape_of(rec):
    return tuple((r, len(vs[0])) for r, vs in rec if vs)


def b1_rules(shapes):
    out = []
    for k, shp in enumerate(sorted(shapes)):
        prem = [(False, "ent", ("?a",)), (False, "ent", ("?b",))]
        for r, n in shp:
            args = tuple(f"?v_{r}_{j}" for j in range(n))
            prem += [(False, r, ("?a",) + args), (False, r, ("?b",) + args)]
        prem.append((True, "same", ("?a", "?b")))
        out.append((f"dup_b1_{k}", prem, [("dup_ind", ("?a", "?b"))]))
    return out


def b2_rules(shapes):
    out = []
    for k, shp in enumerate(sorted(shapes)):
        prem = [(False, "ent", ("?a",))]
        cls = ("sk", "cls") + tuple(r for r, _ in shp)
        for r, n in shp:
            args = tuple(f"?v_{r}_{j}" for j in range(n))
            prem.append((False, r, ("?a",) + args))
            cls += args
        out.append((f"cls_b2_{k}", prem, [("ind_class", ("?a", cls))]))
    ev = ("dup_b2", [(False, "ind_class", ("?a", "?c")), (False, "ind_class", ("?b", "?c")), (True, "same", ("?a", "?b"))], [("dup_ind", ("?a", "?b"))])
    req = ("uniq_ind", [(False, "ind_class", ("?a", "?c")), (False, "ind_class", ("?b", "?c"))], [("!same", ("?a", "?b"))])
    return out, ev, req


def sigma_s(rules):
    return sum(len(p) + len(h) for _, p, h in rules)


def pairs_of(W):
    return {tuple(sorted(p)) for p in W.by.get("dup_ind", ())}


def analyze(F0, ents, rels, extra=None):
    recs = {e: record(F0, e, rels, extra) for e in ents}
    facts = [("ent", (e,)) for e in ents]
    for e, rec in recs.items():
        for r, vs in rec:
            for v in vs:
                facts.append((r, (e,) + v))
    byk = collections.defaultdict(list)
    for e, rec in recs.items():
        byk[rec].append(e)
    direct = {tuple(sorted((a, b))) for v in byk.values() for i, a in enumerate(v) for b in v[i + 1:]}
    shapes = {shape_of(rec) for rec in recs.values()}
    r1 = b1_rules(shapes)
    X.reset(); W1 = X.close(r1, facts); c1 = dict(X.COUNT)
    cl, ev, req = b2_rules(shapes)
    X.reset(); W2 = X.close(cl + [ev], facts); c2 = dict(X.COUNT)
    p1, p2 = pairs_of(W1), pairs_of(W2)
    one = repr(X._skeleton(("one_structure", [(False, "sig_class", ("?var1", "?var3")), (False, "sig_class", ("?var2", "?var3"))], [("!same", ("?var1", "?var2"))]), {"R"})[0])
    return dict(
        n_entities=len(ents), n_shapes=len(shapes), groups=sorted((len(v) for v in byk.values() if len(v) > 1), reverse=True), n_classes=len(byk),
        direct_pairs=len(direct), direct=direct,
        b1=dict(n_rules=len(r1), sigma_s=sigma_s(r1), caps=sorted(uses(r1)), pairs=len(p1), equal_direct=(p1 == direct), count=c1),
        b2=dict(n_rules=len(cl) + 1, sigma_s=sigma_s(cl) + sigma_s([ev]), caps=sorted(uses(cl + [ev])), pairs=len(p2), equal_direct=(p2 == direct), count=c2,
                req_skeleton_equals_one_structure=(repr(X._skeleton(req, {"R"})[0]) == one)),
    )


def control(F0, ents, rels, mutate):
    recs = {e: record(F0, e, rels) for e in ents}
    firsts = {}
    for e, rec in recs.items():
        firsts.setdefault(shape_of(rec), e)
    extra, new, expect = {}, [], set()
    for k, (shp, e) in enumerate(sorted(firsts.items())):
        c = f"{e}~{'mut' if mutate else 'copy'}{k}"
        new.append(c)
        for r, vs in recs[e]:
            vs2 = tuple(vs)
            if mutate and r == recs[e][0][0]:
                vs2 = tuple(tuple(list(v[:-1]) + [str(v[-1]) + "_m"]) for v in vs)
            extra[(c, r)] = vs2
        if not mutate:
            expect |= {tuple(sorted((x, c))) for x in ents if recs[x] == recs[e]}
    res = analyze(F0, ents + new, rels, extra)
    # 元の世界の組を除いた、写しが作った組
    base = analyze(F0, ents, rels)
    added = res["direct"] - base["direct"]
    ok = lambda p: ({tuple(x) for x in p} if False else True)
    return dict(n_added=len(new), expected=len(expect), direct_added=len(added), direct_added_equals_expected=(added == expect),
                b1_equal_direct=res["b1"]["equal_direct"], b2_equal_direct=res["b2"]["equal_direct"], b1_pairs=res["b1"]["pairs"], b2_pairs=res["b2"]["pairs"], direct_pairs=res["direct_pairs"])


def multivalued(F0, ents):
    out = {}
    for r in ("r_below", "r_ind_kind", "r_overlap", "r_kmp", "r_visible"):
        recs = {e: tuple(sorted(values(F0, e, r))) for e in ents}
        mult = collections.Counter(len(v) for v in recs.values())
        byk = collections.defaultdict(list)
        for e, v in recs.items():
            byk[v].append(e)
        pairs = sum(len(v) * (len(v) - 1) // 2 for v in byk.values())
        out[r] = dict(multiplicity=dict(sorted(mult.items())), classes=len(byk), pairs=pairs)
    return out


def main():
    F0, inds, ifacts, kinds = entities()
    levels = {"f1": ["is"], "f2": ["is", "domain"], "f3": ["is", "domain", "r_named", "r_kind"], "f3b": ["is", "domain", "r_kind"]}
    out = dict(sizes=dict(individuals=len(inds), ifacts=len(ifacts), kinds=dict(kinds)), levels={}, ifact={}, controls={}, multivalued=multivalued(F0, inds))
    for name, rels in levels.items():
        a = analyze(F0, inds, rels)
        a.pop("direct"); out["levels"][name] = a
        out["controls"][name] = dict(C1=control(F0, inds, rels, False), C2=control(F0, inds, rels, True))
    fr = ["fact_verb", "fact_from", "fact_to"]
    a = analyze(F0, ifacts, fr); a.pop("direct"); out["ifact"] = a
    out["controls"]["ifact"] = dict(C1=control(F0, ifacts, fr, False), C2=control(F0, ifacts, fr, True))
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "cells.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=list), encoding="utf-8")
    print(json.dumps({k: v for k, v in out.items() if k != "controls"}, ensure_ascii=False, default=list)[:2500])
    print(json.dumps(out["controls"], ensure_ascii=False))


if __name__ == "__main__":
    main()
