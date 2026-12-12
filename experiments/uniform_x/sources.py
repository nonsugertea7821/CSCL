"""前例 P1〜P5 のソース（元の形）。各関数は {name, rules0, base, ans} を返す。案の形は x.py の操作が作る（ここでは手で書かない）。"""
import copy
import importlib.util
import random
from functools import lru_cache

import x as X
from x import E, T, isvar, HERE

_spec = importlib.util.spec_from_file_location("ulm_run", HERE.parent / "universal_law_measure" / "run.py")
ULM = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ULM)


@lru_cache(maxsize=1)
def lib():
    TT, O, V = ULM.load()
    laws = T.law_rules(O)
    F0 = T.Facts(TT.syntax_facts()); T.evaluate(laws, F0, V)
    return TT, O, V, laws, F0


def _p5_ids(laws, V):
    sh = {lid: ULM.py_shape(l, V) for lid, l in laws}
    return {lid for lid, s in sh.items() if s in ("incl", "comp")}


def src_p5():
    TT, O, V, laws, F0 = lib()
    S46 = _p5_ids(laws, V)
    rules0 = [E.to_rule(lid, l, V) for lid, l in laws if lid in S46]
    heads = {h[0] for _, _, hs in rules0 for h in hs}
    others = {T.atom(f)[1] for lid, l in laws if lid not in S46 for f in l["derive"]}
    only = sorted(heads - others)
    prem = {a[1] for _, p, _ in rules0 for a in p}
    base = [(r, xs) for r in sorted(prem | heads) for xs in F0.by.get(r, ()) if r not in only]
    return dict(name="P5", rules0=rules0, base=base, ans=only)


def src_p1():
    TT, O, V, laws, F0 = lib()
    placed = {lid: l for lid, l in laws if lid in ULM.PLACED9}
    assert len(placed) == 9
    rest = [(lid, l) for lid, l in laws if lid not in ULM.PLACED9]
    F1 = T.Facts(TT.syntax_facts()); T.evaluate(rest, F1, V)
    used = sorted({T.atom(f)[1] for l in placed.values() for f in l["assume"]} | {"r_placed"})
    base = [(r, xs) for r in used if r != "r_placed" for xs in F1.by.get(r, ())]
    rules0 = [E.to_rule(lid, placed[lid], V) for lid in ULM.PLACED9]
    return dict(name="P1", rules0=rules0, base=base, ans=["r_placed"])


def _vars_in_order(atoms):
    out = []
    for _, rel, args in atoms:
        for a in (rel,) + tuple(args):
            if isvar(a) and a not in out:
                out.append(a)
    return out


def src_p2():
    TT, O, V, laws, F0 = lib()
    cons = [(lid, l) for lid, l in laws if l["require"] and not l["derive"]]
    cls = {lid: ULM.classify(l, V) for lid, l in cons}
    matched = [lid for lid, c in cls.items() if c]
    rels = sorted({r for lid in matched for r in cls[lid][1]})
    byid = dict(cons)
    rules0, ans = [], []
    for lid in matched:
        name, prem, _ = E.to_rule(lid, byid[lid], V)
        for i, f in enumerate(byid[lid]["require"]):
            neg, rel, args = T.atom(f)
            args = tuple(("?" + a if a in V else a) for a in args)
            p = list(prem) + [(not bool(neg), rel, args)]
            rules0.append((f"w_{lid}_{i}", p, [("viol_" + lid, tuple(_vars_in_order(p)))]))
        ans.append("viol_" + lid)
    base = [(r, xs) for r in rels for xs in F0.by.get(r, ())]
    return dict(name="P2", rules0=rules0, base=base, ans=sorted(set(ans)))


def src_p4():
    rng = random.Random(20261212)
    rels = ["R0", "R1", "R2"]
    x, y, u, v = "?x", "?y", "?u", "?v"
    rules0 = []
    for r in rels:
        e = "eq_" + r
        rules0 += [(f"{r}_id", [(False, r, (x, y))], [(e, (x, y))]),
                   (f"{r}_first", [(False, r, (u, y)), (False, "cc", (x, u))], [(e, (x, y))]),
                   (f"{r}_second", [(False, r, (x, v)), (False, "cc", (y, v))], [(e, (x, y))]),
                   (f"{r}_both", [(False, r, (u, v)), (False, "cc", (x, u)), (False, "cc", (y, v))], [(e, (x, y))])]
    els = list(range(6)); k = rng.choice([2, 3])
    cls = {e: rng.randrange(k) for e in els}
    base = [("cc", (a, b)) for a in els for b in els if cls[a] == cls[b]]
    for r in rels:
        for _ in range(rng.randint(2, 6)):
            base.append((r, (rng.choice(els), rng.choice(els))))
    return dict(name="P4", rules0=rules0, base=sorted(set(base), key=repr), ans=["eq_" + r for r in rels])


def extend_gamma(O, V):
    """Γ1: 46 本に、導ける包含（推移）と、導く関係を広げた合成を足した O を返す。"""
    O2 = copy.deepcopy(O)
    laws = dict(T.law_rules(O2))
    sh = {lid: ULM.py_shape(l, V) for lid, l in laws.items()}
    inc = {}
    for lid, l in laws.items():
        if sh[lid] == "incl":
            inc.setdefault(T.atom(l["assume"][0])[1], set()).add(T.atom(l["derive"][0])[1])
    direct = {(a, b) for a in inc for b in inc[a]}
    clo = set(direct)
    ch = True
    while ch:
        ch = False
        for (a, b) in list(clo):
            for (c, d) in list(clo):
                if b == c and a != d and (a, d) not in clo:
                    clo.add((a, d)); ch = True
    tmpl = next(l for lid, l in laws.items() if sh[lid] == "incl")
    for a, c in sorted(clo - direct):
        l = copy.deepcopy(tmpl)
        l["assume"][0]["is"] = a; l["derive"][0]["is"] = c
        O2["laws"][f"syn_incl_{a}_{c}"] = l
    for lid, l in list(laws.items()):
        if sh[lid] == "comp":
            t = T.atom(l["derive"][0])[1]
            for tt in sorted(inc.get(t, ())):
                l2 = copy.deepcopy(l)
                l2["derive"][0]["is"] = tt
                O2["laws"][f"syn_comp_{lid}_{tt}"] = l2
    return O2


def src_p3():
    TT, O, V, laws, F0 = lib()
    S46 = _p5_ids(laws, V)
    O2 = extend_gamma(O, V)
    G = [(lid, E.to_rule(lid, l, V)) for lid, l in T.law_rules(O2) if lid in S46 or lid.startswith("syn_")]
    W = "?_w"
    sub = lambda a: ("s" + a if isvar(a) else a)
    rules0, base, ans = [], [], []
    for g, (_, prem, heads) in G:
        rules0.append((g, [(False, "in_" + g, (W,))] + [(n, r, (W,) + tuple(a)) for n, r, a in prem], [(r, (W,) + tuple(a)) for r, a in heads]))
    for t, (_, prem, heads) in G:
        wt = ("w", t)
        base.append(("is_" + t, (wt,)))
        for g, _ in G:
            if g != t:
                base.append(("in_" + g, (wt,)))
        for n, r, a in prem:
            base.append((r, (wt,) + tuple(sub(x) for x in a)))
        rules0.append(("obs_" + t, [(False, "is_" + t, (W,))] + [(False, r, (W,) + tuple(sub(x) for x in a)) for r, a in heads], [("thm_" + t, (W,))]))
        ans.append("thm_" + t)
    return dict(name="P3", rules0=rules0, base=base, ans=ans)


SOURCES = {"P1": src_p1, "P2": src_p2, "P3": src_p3, "P4": src_p4, "P5": src_p5}
