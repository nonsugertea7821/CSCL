#!/usr/bin/env python3
"""#216 で数えただけだった案 B の P2 と、案 B と案 C の併用を、実行して測る（README「手順の追加の記録」）。使い方: python3 -I run_open.py b2 | bc | all。判定はしない。"""
import json, random, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import engine as E
import run as R
T = E.T
RES = HERE / "results"


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str), encoding="utf-8")


def vars_of(atoms):
    return sorted({a for _, _, args in atoms for a in args if E.isvar(a)})


def viol_rules(nm, params, plain):
    """型 nm の違反の事実を導く規則（求める文ごとに 1 本）。plain=False なら案 B の形に直す。"""
    prem, reqs, ps = R.SCHEMA[nm]
    decl = (False, "decl_" + nm, tuple("?" + p for p in ps))
    out = []
    for i, (neg, rel, args) in enumerate(reqs):
        p = [decl] + list(prem) + [(not neg, rel, args)]
        vs = vars_of(p)
        head = ("viol_" + nm, tuple("?" + q for q in ps) + tuple(v for v in vs if v not in ["?" + q for q in ps]))
        r = ("v_%s_%d" % (nm, i), p, [head])
        out.append(r if plain else E.reify_rule(*r))
    return out


def cmd_b2(N=20):
    TT, O, V = R.load()
    allrules = T.law_rules(O)
    F = T.Facts(TT.syntax_facts()); T.evaluate(allrules, F, V)
    cons = [(lid, l) for lid, l in allrules if l["require"] and not l["derive"]]
    cls = {lid: R.classify(l, V) for lid, l in cons}
    matched = [lid for lid, c in cls.items() if c]
    decl = {lid: cls[lid] for lid in matched}
    decls = sorted({(nm, tuple(rs)) for nm, rs in decl.values()})
    rels_inv = sorted({r for nm, rs in decl.values() for r in rs})

    def orig_viol(W):
        out = {}
        for lid in matched:
            s = set()
            for b in T.matches(O["laws"][lid]["assume"], W, V):
                for f in O["laws"][lid]["require"]:
                    if next(T.matches([f], W, V, b), None) is None:
                        s.add(tuple(sorted(map(repr, (b[k] for k in sorted(b))))))
            out[lid] = s
        return out

    def schema_via(W, plain):
        W2 = T.Facts([(r, xs) for r in rels_inv for xs in W.by.get(r, ())])
        for nm, rs in decls:
            W2.add("decl_" + nm, tuple(rs))
        base = E.copy_facts(W2)
        if not plain:
            base = E.reify_facts(W2)
        res = {}
        for nm, rs in decls:
            rules = viol_rules(nm, rs, plain)
            Wk = E.copy_facts(base) if plain else base
            E.run(rules, Wk)
            got = E.unreify(Wk, "viol_" + nm) if not plain else set(Wk.by.get("viol_" + nm, ()))
            k = len(R.SCHEMA[nm][2])
            res[(nm, rs)] = {tuple(sorted(map(repr, x[k:]))) for x in got if tuple(x[:k]) == tuple(rs)}
        return res

    def compare(W):
        po = orig_viol(W)
        a = schema_via(W, True)
        b = schema_via(W, False)
        eqA = eqB = True
        for (nm, rs), sv in b.items():
            laws = [lid for lid in matched if decl[lid] == (nm, list(rs))]
            ov = set().union(*[po[l] for l in laws])
            eqB &= ov == sv
            eqA &= ov == a[(nm, rs)]
        return eqA, eqB, sum(len(s) for s in po.values())

    t0 = time.time()
    eqA0, eqB0, nv0 = compare(F)
    t_one = time.time() - t0
    rng = random.Random(20261212)
    allvals = sorted({x for r in rels_inv for xs in F.by.get(r, ()) for x in xs}, key=repr)
    agreeA = agreeB = viol = 0
    for t in range(N):
        W = E.copy_facts(F)
        for _ in range(rng.randint(1, 5)):
            W.add(rng.choice(rels_inv), tuple(rng.choice(allvals) for _ in range(2)))
        a, b, nv = compare(W)
        agreeA += a; agreeB += b; viol += nv > 0
    rulesB = [r for nm, rs in decls for r in viol_rules(nm, rs, False)]
    out = dict(laws=len(matched), declarations=len(decls), real_data=dict(same_A=eqA0, same_B=eqB0, violations=nv0), seconds_per_world=round(t_one, 1),
               worlds=N, worlds_agree_A=agreeA, worlds_agree_B=agreeB, worlds_with_violation=viol,
               sigma_B_run=dict(L=len(rulesB), S=E.sentences(rulesB)))
    dump("open_b2", out); print(out)
    return out


def cmd_bc():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    SF = R.struct_facts(O, V)
    META = R.META0 + R.META1
    t0 = time.time()
    P = E.copy_facts(SF); E.run(R.META0, P); E.run(R.META1, P)
    inc_p, comp_p = set(P.by.get("incl", ())), set(P.by.get("comp", ()))
    tC = time.time() - t0
    t0 = time.time()
    RB = [E.reify_rule(*m) for m in META]
    Rf = E.reify_facts(SF)
    E.run(RB[:len(R.META0)], Rf); E.run(RB[len(R.META0):], Rf)
    inc_b, comp_b = E.unreify(Rf, "incl"), E.unreify(Rf, "comp")
    tB = time.time() - t0
    out = dict(incl_C=len(inc_p), comp_C=len(comp_p), incl_CB=len(inc_b), comp_CB=len(comp_b), incl_equal=inc_p == inc_b, comp_equal=comp_p == comp_b,
               seconds_C=round(tC, 1), seconds_CB=round(tB, 1),
               sigma=dict(C=dict(L=len(META), S=E.sentences(META), F=sum(len(v) for v in SF.by.values())),
                          CB=dict(L=len(RB), S=E.sentences(RB), F=sum(1 + len(xs) for v in SF.by.values() for xs in v))))
    dump("open_bc", out); print(out)
    return out


def cmd_fam217():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    cons = [(l, x) for l, x in laws if x["require"] and not x["derive"] and not R.classify(x, V)]
    ROLE = {"from", "to", "new", "r_end_from", "r_end_to", "r_end_new_kind", "r_kmp", "r_kmw"}
    def canon(l):
        vm, rm = {}, {}
        def nm(a):
            if a in V:
                return vm.setdefault(a, "v%d" % len(vm))
            if a in ROLE:
                return rm.setdefault(a, "ρ%d" % len(rm))
            return a
        A = [(n, nm(r), tuple(nm(a) for a in args)) for n, r, args in map(T.atom, l["assume"])]
        Q = [(n, nm(r), tuple(nm(a) for a in args)) for n, r, args in map(T.atom, l["require"])]
        return repr((A, Q))
    g = {}
    for lid, l in cons:
        g.setdefault(canon(l), []).append(lid)
    out = dict(outside_types=len(cons), shapes_after_role_variable=len(g), families=[v for v in g.values() if len(v) > 1])
    dump("open_fam217", out); print(out)
    return out


def struct_facts2(O, V):
    """案 C の構造の事実に、求める文の事実を足したもの。"""
    SF = R.struct_facts(O, V)
    for lid, l in T.law_rules(O):
        if l["derive"]:
            SF.add("hasder", (lid,))
        if len(l["require"]) >= 2:
            SF.add("hasrq2", (lid,))
        for j, f in enumerate(l["require"]):
            q = ("q", lid, j)
            SF.add("rq", (q, lid)); SF.add("rq_idx", (q, j))
            neg, rel, args = T.atom(f)
            SF.add("rqrel", (q, rel))
            if neg:
                SF.add("rqneg", (q,))
            for k, a in enumerate(args):
                SF.add(f"rq{k}", (q, a))
    return SF


def type_rules():
    P = lambda i, p: [(False, "pre", (p, "?L")), (False, "pre_idx", (p, i)), (True, "negp", (p,))]
    V2 = lambda *vs: [(False, "isvar", (v,)) for v in vs]
    base = [(True, "hasder", ("?L",)), (True, "hasrq2", ("?L",))]
    Q = lambda neg_req=False: [(False, "rq", ("?r", "?L")), (False, "rq_idx", ("?r", 0))] + ([(False, "rqneg", ("?r",))] if neg_req else [(True, "rqneg", ("?r",))])
    two = P(0, "?p") + P(1, "?q") + [(True, "has3", ("?L",))]
    one = P(0, "?p") + [(True, "has2", ("?L",))]
    nd = lambda *ps: [(True, "same", p) for p in ps]
    rel = lambda p, r: [(False, "rel", (p, r))]
    a = lambda p, k, t: [(False, f"a{k}", (p, t))]
    rr = lambda r, t0, t1: [(False, "rq0", (r, t0)), (False, "rq1", (r, t1))]
    rules = []
    rules.append(("t_fd", base + two + Q() + [(False, "rqrel", ("?r", "same"))] + rel("?p", "?R") + rel("?q", "?R") + a("?p", 0, "?k") + a("?q", 0, "?k") + a("?p", 1, "?a") + a("?q", 1, "?b")
                  + rr("?r", "?a", "?b") + V2("?k", "?a", "?b") + nd(("?a", "?b"), ("?k", "?a"), ("?k", "?b")) + [(True, "same", ("?R", "same"))], [("t_fd", ("?L",))]))
    rules.append(("t_inj", base + two + Q() + [(False, "rqrel", ("?r", "same"))] + rel("?p", "?R") + rel("?q", "?R") + a("?p", 1, "?c") + a("?q", 1, "?c") + a("?p", 0, "?x") + a("?q", 0, "?y")
                  + rr("?r", "?x", "?y") + V2("?c", "?x", "?y") + nd(("?x", "?y"), ("?x", "?c"), ("?y", "?c")) + [(True, "same", ("?R", "same"))], [("t_inj", ("?L",))]))
    rules.append(("t_antisym", base + two + Q() + [(False, "rqrel", ("?r", "same"))] + rel("?p", "?R") + rel("?q", "?R") + a("?p", 0, "?x") + a("?p", 1, "?y") + a("?q", 0, "?y") + a("?q", 1, "?x")
                  + rr("?r", "?x", "?y") + V2("?x", "?y") + nd(("?x", "?y")) + [(True, "same", ("?R", "same"))], [("t_antisym", ("?L",))]))
    rules.append(("t_asym", base + one + Q(True) + rel("?p", "?R") + [(False, "rqrel", ("?r", "?R"))] + a("?p", 0, "?x") + a("?p", 1, "?y") + rr("?r", "?y", "?x") + V2("?x", "?y") + nd(("?x", "?y"))
                  + [(True, "same", ("?R", "same"))], [("t_asym", ("?L",))]))
    rules.append(("t_irrefl", base + one + Q(True) + rel("?p", "?R") + [(False, "rqrel", ("?r", "same"))] + a("?p", 0, "?x") + a("?p", 1, "?y") + rr("?r", "?x", "?y") + V2("?x", "?y") + nd(("?x", "?y"))
                  + [(True, "same", ("?R", "same"))], [("t_irrefl", ("?L",))]))
    rules.append(("t_incl", base + one + Q() + rel("?p", "?R") + [(False, "rqrel", ("?r", "?Q"))] + a("?p", 0, "?x") + a("?p", 1, "?y") + rr("?r", "?x", "?y") + V2("?x", "?y") + nd(("?x", "?y"), ("?R", "?Q"))
                  + [(True, "same", ("?R", "same")), (True, "same", ("?Q", "same"))], [("t_incl", ("?L",))]))
    rules.append(("t_trans", base + two + Q() + rel("?p", "?R") + rel("?q", "?R") + [(False, "rqrel", ("?r", "?R"))] + a("?p", 0, "?x") + a("?p", 1, "?y") + a("?q", 0, "?y") + a("?q", 1, "?z")
                  + rr("?r", "?x", "?z") + V2("?x", "?y", "?z") + nd(("?x", "?y"), ("?y", "?z"), ("?x", "?z")) + [(True, "same", ("?R", "same"))], [("t_trans", ("?L",))]))
    return rules


def cmd_c2():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    SF = struct_facts2(O, V)
    E.run(R.META0, SF)
    rules = type_rules()
    E.run(rules, SF)
    names = {"t_fd": "関数従属", "t_inj": "単射", "t_antisym": "反対称", "t_asym": "非対称", "t_irrefl": "反射の否定", "t_incl": "包含の要請", "t_trans": "推移の要請"}
    got = {names[k]: sorted(x[0] for x in SF.by.get(k, ())) for k in names}
    cons = [(lid, l) for lid, l in laws if l["require"] and not l["derive"]]
    py = {}
    for lid, l in cons:
        c = R.classify(l, V)
        if c:
            py.setdefault(c[0], []).append(lid)
    py = {k: sorted(v) for k, v in py.items()}
    out = dict(types=len(names), rules=len(rules), sentences=E.sentences(rules), derived=got, python=py, equal=got == py, n_derived=sum(len(v) for v in got.values()), n_python=sum(len(v) for v in py.values()))
    dump("open_c2", out); print(out)
    return out


def cmd_p4():
    rng = random.Random(20261212)
    rels = ["R0", "R1", "R2"]
    x, y, u, v = "?x", "?y", "?u", "?v"
    def orig_rules():
        out = []
        for r in rels:
            e = "eq_" + r
            out += [(f"{r}_id", [(False, r, (x, y))], [(e, (x, y))]),
                    (f"{r}_first", [(False, r, (u, y)), (False, "cc", (x, u))], [(e, (x, y))]),
                    (f"{r}_second", [(False, r, (x, v)), (False, "cc", (y, v))], [(e, (x, y))]),
                    (f"{r}_both", [(False, r, (u, v)), (False, "cc", (x, u)), (False, "cc", (y, v))], [(e, (x, y))])]
        return out
    D = (False, "declared", ("?R",))
    A = [("A_id", [D, (False, "?R", (x, y))], [("eq3", ("?R", x, y))]),
         ("A_first", [D, (False, "?R", (u, y)), (False, "cc", (x, u))], [("eq3", ("?R", x, y))]),
         ("A_second", [D, (False, "?R", (x, v)), (False, "cc", (y, v))], [("eq3", ("?R", x, y))]),
         ("A_both", [D, (False, "?R", (u, v)), (False, "cc", (x, u)), (False, "cc", (y, v))], [("eq3", ("?R", x, y))])]
    O_ = orig_rules()
    same = 0; n_o = n_a = 0
    for t in range(50):
        els = list(range(6))
        k = rng.choice([2, 3])
        cls = {e: rng.randrange(k) for e in els}
        W = T.Facts()
        for a in els:
            for b in els:
                if cls[a] == cls[b]:
                    W.add("cc", (a, b))
        for r in rels:
            for _ in range(rng.randint(2, 6)):
                W.add(r, (rng.choice(els), rng.choice(els)))
        WO = E.copy_facts(W); E.run(O_, WO)
        WA = E.copy_facts(W)
        for r in rels:
            WA.add("declared", (r,))
        E.run(A, WA)
        so = {(r, a, b) for r in rels for a, b in WO.by.get("eq_" + r, ())}
        sa = {tuple(xs) for xs in WA.by.get("eq3", ())}
        same += so == sa; n_o += len(so)
    out = dict(worlds=50, same=same, eq_facts_total=n_o, sigma=dict(O=dict(L=len(O_), S=E.sentences(O_)), A=dict(L=len(A), S=E.sentences(A), D=len(rels))))
    dump("open_p4", out); print(out)
    return out


if __name__ == "__main__":
    c = sys.argv[1] if len(sys.argv) > 1 else "all"
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    if c in ("c2", "all"):
        print("== c2"); cmd_c2()
    if c in ("fam217", "all"):
        print("== fam217"); cmd_fam217()
    if c in ("p4", "all"):
        print("== p4"); cmd_p4()
    if c in ("bc", "all"):
        print("== bc"); cmd_bc()
    if c in ("b2", "all"):
        print("== b2"); cmd_b2(N)
