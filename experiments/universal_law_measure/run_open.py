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


if __name__ == "__main__":
    c = sys.argv[1] if len(sys.argv) > 1 else "all"
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    if c in ("bc", "all"):
        print("== bc"); cmd_bc()
    if c in ("b2", "all"):
        print("== b2"); cmd_b2(N)
