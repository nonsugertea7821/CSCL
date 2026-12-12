#!/usr/bin/env python3
"""量化の範囲 4 項の組み合わせの測定（README.md の手順）。使い方: python3 -I run.py p5。判定はしない。
P5 の部分閉包の試験: 46 本（包含 26・合成 20）だけが導く 12 の関係を空にした世界から、案の形で閉じて、元の集合に戻るか。"""
import itertools, json, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "universal_law_measure"))
import engine as E
import run as R
T = E.T
RES = HERE / "results"; RES.mkdir(exist_ok=True)


COUNT = {"scan": 0, "add": 0}
_find, _has, _add = T.Facts.find, T.Facts.has, T.Facts.add


def _count_find(self, rel, pat):
    cands = None
    for i, x in enumerate(pat):
        if x is not None:
            c = self.idx.get((rel, i, x), set())
            cands = c if cands is None or len(c) < len(cands) else cands
    pool = self.by.get(rel, ()) if cands is None else list(cands)
    COUNT["scan"] += len(pool)
    for xs in pool:
        if len(xs) == len(pat) and all(p is None or p == x for p, x in zip(pat, xs)):
            yield xs


def _count_has(self, rel, xs):
    COUNT["scan"] += 1
    return _has(self, rel, xs)


def _count_add(self, rel, xs):
    r = _add(self, rel, xs)
    if r:
        COUNT["add"] += 1
    return r


T.Facts.find, T.Facts.has, T.Facts.add = _count_find, _count_has, _count_add


def reset():
    COUNT["scan"] = COUNT["add"] = 0


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str), encoding="utf-8")


def nf(F):
    return sum(len(v) for v in F.by.values())


def nr(F):
    return sum(1 + len(xs) for v in F.by.values() for xs in v)


INCL_U = ("u_incl", [(False, "incl", ("?R", "?S")), (False, "?R", ("?x", "?y"))], [("?S", ("?x", "?y"))])
COMP_U = ("u_comp", [(False, "comp1", ("?d", "?R")), (False, "comp2", ("?d", "?S")), (False, "comp3", ("?d", "?T")),
                     (False, "?R", ("?x", "?z")), (False, "?S", ("?z", "?y"))], [("?T", ("?x", "?y"))])


def meta_rules():
    out = list(R.META0)
    for name, prem, heads in R.META1:
        if name == "comp":
            heads = [("comp1", ("?h", "?R")), ("comp2", ("?h", "?S")), ("comp3", ("?h", "?T"))]
        out.append((name, prem, heads))
    return out


def setup():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    shapes = {lid: R.py_shape(l, V) for lid, l in laws}
    f1 = sorted(l for l, s in shapes.items() if s == "incl"); f2 = sorted(l for l, s in shapes.items() if s == "comp")
    S46 = set(f1) | set(f2)
    rules46 = [E.to_rule(lid, l, V) for lid, l in laws if lid in S46]
    heads = {h[0] for _, _, hs in rules46 for h in hs}
    others = {T.atom(f)[1] for lid, l in laws if lid not in S46 for f in l["derive"]}
    only46 = sorted(heads - others)
    prem = {a[1] for _, p, _ in rules46 for a in p}
    F0 = T.Facts(TT.syntax_facts()); T.evaluate(laws, F0, V)
    W0 = T.Facts([(r, xs) for r in prem | heads for xs in F0.by.get(r, ()) if r not in only46])
    inc_py, comp_py = R.decls(T, O, f1, f2)
    decl = T.Facts()
    for a, b, lid in inc_py:
        decl.add("incl", (a, b))
    for a, b, c, lid in comp_py:
        d = ("d", lid)
        decl.add("comp1", (d, a)); decl.add("comp2", (d, b)); decl.add("comp3", (d, c))
    expect = {h: set(F0.by.get(h, ())) for h in only46}
    return dict(O=O, V=V, rules46=rules46, only46=only46, W0=W0, decl=decl, expect=expect, SF=R.struct_facts(O, V), n_inc=len(inc_py), n_comp=len(comp_py))


def cell(S, X):
    """S ⊆ {R, F, L}。戻り値: 出力が元と同じか、σ、秒。"""
    Rr, Ff, Ll = "R" in S, "F" in S, "L" in S
    t0 = time.time()
    orig = X["rules46"]
    reset()
    univ = [INCL_U, COMP_U]
    meta = meta_rules()
    rt = (lambda r: E.reify_rule(*r)) if Ff else (lambda r: r)
    W0 = X["W0"]
    # 世界
    store = E.reify_facts(W0) if Ff else E.copy_facts(W0)
    n_decl_sent = 0
    if Ll:
        SF = E.reify_facts(X["SF"]) if Ff else E.copy_facts(X["SF"])
        for f in (SF.by if True else {}):
            for xs in SF.by[f]:
                store.add(f, xs)
        E.run([rt(m) for m in meta[:len(R.META0)]], store)
        E.run([rt(m) for m in meta[len(R.META0):]], store)
    elif Rr:
        D = E.reify_facts(X["decl"]) if Ff else X["decl"]
        for f in D.by:
            for xs in D.by[f]:
                store.add(f, xs)
        n_decl_sent = nr(X["decl"]) if Ff else nf(X["decl"])
    rules = [rt(u) for u in univ] if Rr else [rt(o) for o in orig]
    E.run(rules, store)
    steps = dict(COUNT)
    got = {}
    for h in X["only46"]:
        got[h] = E.unreify(store, h) if Ff else set(store.by.get(h, ()))
    same = all(got[h] == X["expect"][h] for h in X["only46"])
    # σ
    sig_L = len(rules) + (len(orig) if (Ll and Rr) else 0) + (len(meta) if Ll else 0)
    sig_S = E.sentences(rules) + (E.sentences([rt(o) for o in orig]) if (Ll and Rr) else 0) + (E.sentences([rt(m) for m in meta]) if Ll else 0)
    sig_F = (nr(store) if Ff else nf(store))
    return dict(subset="".join(sorted(S)) or "∅", same=same, sigma=dict(L=sig_L, S=sig_S, D=0 if Ll else n_decl_sent, W=len(S), F=sig_F), seconds=round(time.time() - t0, 1), steps=steps,
                derived=sum(len(v) for v in got.values()))


def cmd_p5():
    X = setup()
    out = {}
    for k in range(0, 4):
        for S in itertools.combinations("RFL", k):
            c = cell(set(S), X)
            out[c["subset"]] = c
            print(c)
    dump("p5_cells", dict(only46=X["only46"], expected=sum(len(v) for v in X["expect"].values()), cells=out))


# ---------------------------------------------------------------- P2
import random
import run_open as RO


def vars_of(atoms):
    return sorted({a for _, _, args in atoms for a in args if E.isvar(a)})


def schema_rules(nm):
    prem, reqs, ps = R.SCHEMA[nm]
    dec = [(False, "decl_" + nm, ("?L", "?O"))] + ([(False, "declq", ("?L", "?Q"))] if "Q" in ps else [])
    out = []
    for i, (neg, rel, args) in enumerate(reqs):
        p = dec + list(prem) + [(not neg, rel, args)]
        vs = [v for v in vars_of(p) if v not in ("?L", "?O", "?Q")]
        out.append(("v_%s_%d" % (nm, i), p, [("viol_" + nm, ("?L",) + tuple(vs))]))
    return out


def law_rules_plain(lid, l, V):
    """制約 1 本の違反の規則（元の法則）。"""
    name, prem, _ = E.to_rule(lid, l, V)
    out = []
    for i, f in enumerate(l["require"]):
        neg, rel, args = T.atom(f)
        args = tuple(("?" + a if a in V else a) for a in args)
        p = list(prem) + [(not bool(neg), rel, args)]
        vs = vars_of(p)
        out.append((f"w_{lid}_{i}", p, [("viol_" + lid, tuple(vs))]))
    return out


def type_rules_decl():
    """#213 の型の判定の規則を、宣言の事実（decl_<型>(法則, 関係)・declq）を導く形に直したもの。"""
    names = {"t_fd": "関数従属", "t_inj": "単射", "t_antisym": "反対称", "t_asym": "非対称", "t_irrefl": "反射の否定", "t_incl": "包含の要請", "t_trans": "推移の要請"}
    out = []
    for name, prem, heads in RO.type_rules():
        nm = names[name]
        rel_of_first = [a for a in prem if a[0] is False and a[1] == "rel" and a[2][0] == "?p"][0][2][1]
        hs = [("decl_" + nm, ("?L", rel_of_first))]
        if nm == "包含の要請":
            hs.append(("declq", ("?L", "?Q")))
        out.append((name, prem, hs))
    return out


def cmd_p2():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    F = T.Facts(TT.syntax_facts()); T.evaluate(laws, F, V)
    cons = [(lid, l) for lid, l in laws if l["require"] and not l["derive"]]
    cls = {lid: R.classify(l, V) for lid, l in cons}
    matched = [lid for lid, c in cls.items() if c]
    rels_inv = sorted({r for lid in matched for r in cls[lid][1]})
    byid = dict(cons)
    rules_orig = [r for lid in matched for r in law_rules_plain(lid, byid[lid], V)]
    types = sorted({cls[lid][0] for lid in matched})
    rules_schema = [r for nm in types for r in schema_rules(nm)]
    # 宣言の事実（Python で数えたもの）
    decl_py = T.Facts()
    for lid in matched:
        nm, rs = cls[lid]
        decl_py.add("decl_" + nm, (lid, rs[0]))
        if nm == "包含の要請":
            decl_py.add("declq", (lid, rs[1]))
    # L: 構造の事実から宣言を導く
    SF = RO.struct_facts2(O, V)
    t0 = time.time()
    SFp = E.copy_facts(SF); E.run(R.META0, SFp); tr = type_rules_decl(); E.run(tr, SFp)
    decl_L = T.Facts([(r, xs) for r, s in SFp.by.items() if r.startswith("decl_") or r == "declq" for xs in s])
    same_decl = {r: set(decl_py.by.get(r, ())) for r in set(decl_py.by) | set(decl_L.by)} == {r: set(decl_L.by.get(r, ())) for r in set(decl_py.by) | set(decl_L.by)}
    t_meta = time.time() - t0
    t0 = time.time()
    SFr = E.reify_facts(SF)
    meta_r = [E.reify_rule(*m) for m in R.META0]
    tr_r = [E.reify_rule(*m) for m in tr]
    E.run(meta_r, SFr); E.run(tr_r, SFr)
    decl_Lr = T.Facts()
    for r in list(SFr.by.get("fact_verb", ())):
        sk, rel = r
        if rel.startswith("decl_") or rel == "declq":
            decl_Lr.add(rel, tuple(sk[2:]))
    same_decl_r = {r: set(decl_Lr.by.get(r, ())) for r in set(decl_py.by)} == {r: set(decl_py.by.get(r, ())) for r in set(decl_py.by)} and set(decl_Lr.by) == set(decl_py.by)
    t_meta_r = time.time() - t0

    def orig_viol(W):
        out = {}
        for lid in matched:
            s = set()
            for b in T.matches(byid[lid]["assume"], W, V):
                for f in byid[lid]["require"]:
                    if next(T.matches([f], W, V, b), None) is None:
                        s.add(tuple(sorted(map(repr, (b[k] for k in sorted(b))))))
            out[lid] = s
        return out

    def collect(store, reified):
        res = {lid: set() for lid in matched}
        if reified:
            for sk, rel in store.by.get("fact_verb", ()):
                if rel.startswith("viol_"):
                    t = sk[2:]
                    nm = rel[5:]
                    lid = t[0] if nm in types else nm
                    vals = t[1:] if nm in types else t
                    if lid in res:
                        res[lid].add(tuple(sorted(map(repr, vals))))
        else:
            for rel, s in store.by.items():
                if rel.startswith("viol_"):
                    nm = rel[5:]
                    for t in s:
                        lid = t[0] if nm in types else nm
                        vals = t[1:] if nm in types else t
                        if lid in res:
                            res[lid].add(tuple(sorted(map(repr, vals))))
        return res

    def run_cell(S, W):
        Rr, Ff, Ll = "R" in S, "F" in S, "L" in S
        base = T.Facts([(r, xs) for r in rels_inv for xs in W.by.get(r, ())])
        D = (decl_Lr if Ff else decl_L) if Ll else decl_py
        if Rr:
            rules = rules_schema
            for r_, s in D.by.items():
                for xs in s:
                    base.add(r_, xs)
        else:
            rules = rules_orig
        if Ff:
            st = E.reify_facts(base)
            E.run([E.reify_rule(*r) for r in rules], st)
        else:
            st = E.copy_facts(base)
            E.run(rules, st)
        return collect(st, Ff), st

    rng = random.Random(20261212)
    allvals = sorted({x for r in rels_inv for xs in F.by.get(r, ()) for x in xs}, key=repr)
    worlds = [F]
    for _ in range(6):
        W = E.copy_facts(F)
        for _ in range(rng.randint(1, 5)):
            W.add(rng.choice(rels_inv), tuple(rng.choice(allvals) for _ in range(2)))
        worlds.append(W)
    po = [orig_viol(W) for W in worlds]
    with_viol = sum(1 for p in po if any(p.values()))
    cells = {}
    for k in range(0, 4):
        for S in itertools.combinations("RFL", k):
            S = set(S)
            key = "".join(sorted(S)) or "∅"
            t0 = time.time()
            eq = 0
            reset()
            for W, p in zip(worlds, po):
                got, st = run_cell(S, W)
                eq += got == p
            steps = dict(COUNT)
            Rr, Ff, Ll = "R" in S, "F" in S, "L" in S
            rules = rules_schema if Rr else rules_orig
            rt = (lambda r: E.reify_rule(*r)) if Ff else (lambda r: r)
            meta = R.META0 + tr
            sig_S = E.sentences([rt(r) for r in rules]) + (E.sentences([rt(o) for o in rules_orig]) if (Ll and Rr) else 0) + (E.sentences([rt(m) for m in meta]) if Ll else 0)
            sig_L = len(rules) + (len(rules_orig) if (Ll and Rr) else 0) + (len(meta) if Ll else 0)
            nD = sum(len(s) for s in decl_py.by.values())
            sig_D = 0 if Ll else ((3 * nD) if Ff else nD) if Rr else 0
            sig_F = (nr(st) if Ff else nf(st))
            cells[key] = dict(same_worlds=eq, worlds=len(worlds), sigma=dict(L=sig_L, S=sig_S, D=sig_D, W=len(S), F=sig_F), seconds=round(time.time() - t0, 1), steps=steps)
            print(key, cells[key])
    out = dict(laws=len(matched), types=types, decl_derived_by_L_equal_python=same_decl, decl_derived_by_reified_L_equal_python=same_decl_r, seconds_meta=round(t_meta, 1), seconds_meta_reified=round(t_meta_r, 1),
               worlds_with_violation=with_viol, cells=cells)
    dump("p2_cells", out)
    print({k: v for k, v in out.items() if k != "cells"})


# ---------------------------------------------------------------- P4
FN3 = ("fact_from", "fact_to", "fact_3", "fact_4")


def reify3_rule(name, prem, heads):
    """案 F: 規則の各文を、3 つ以下の位置の文に直す（P4 の eq3 は 3 項）。"""
    out_prem, k = [], 0
    for neg, rel, args in prem:
        if rel == "same":
            out_prem.append((neg, rel, args))
        elif neg:
            out_prem.append((True, "fact_verb", (("sk", rel) + tuple(args), rel)))
        else:
            f = f"?f{k}"; k += 1
            out_prem.append((False, "fact_verb", (f, rel)))
            for pos, nm in zip(args, FN3):
                out_prem.append((False, nm, (f, pos)))
    out_heads = []
    for rel, args in heads:
        sk = ("sk", rel) + tuple(args)
        out_heads.append(("fact_verb", (sk, rel)))
        for pos, nm in zip(args, FN3):
            out_heads.append((nm, (sk, pos)))
    return (name, out_prem, out_heads)


def reify3_facts(F):
    out = T.Facts()
    for r, s in F.by.items():
        for xs in s:
            sk = ("sk", r) + tuple(xs)
            out.add("fact_verb", (sk, r))
            for pos, nm in zip(xs, FN3):
                out.add(nm, (sk, pos))
    return out


def unreify3(F, rel):
    return {tuple(sk[2:]) for (sk, r) in F.by.get("fact_verb", ()) if r == rel}


def p4_rules():
    rels = ["R0", "R1", "R2"]
    x, y, u, v = "?x", "?y", "?u", "?v"
    O_ = []
    for r in rels:
        e = "eq_" + r
        O_ += [(f"{r}_id", [(False, r, (x, y))], [(e, (x, y))]),
               (f"{r}_first", [(False, r, (u, y)), (False, "cc", (x, u))], [(e, (x, y))]),
               (f"{r}_second", [(False, r, (x, v)), (False, "cc", (y, v))], [(e, (x, y))]),
               (f"{r}_both", [(False, r, (u, v)), (False, "cc", (x, u)), (False, "cc", (y, v))], [(e, (x, y))])]
    D = (False, "declared", ("?R",))
    A = [("A_id", [D, (False, "?R", (x, y))], [("eq3", ("?R", x, y))]),
         ("A_first", [D, (False, "?R", (u, y)), (False, "cc", (x, u))], [("eq3", ("?R", x, y))]),
         ("A_second", [D, (False, "?R", (x, v)), (False, "cc", (y, v))], [("eq3", ("?R", x, y))]),
         ("A_both", [D, (False, "?R", (u, v)), (False, "cc", (x, u)), (False, "cc", (y, v))], [("eq3", ("?R", x, y))])]
    return rels, O_, A


def p4_struct(O_):
    F = T.Facts()
    for name, prem, _ in O_:
        for i, (_, rel, _a) in enumerate(prem):
            p = ("p", name, i)
            F.add("pre", (p, name)); F.add("pre_idx", (p, i)); F.add("rel", (p, rel))
    return F


P4_META = [R.META0[0],
           ("declared_of_id", [(False, "pre", ("?p", "?L")), (False, "pre_idx", ("?p", 0)), (False, "rel", ("?p", "?R")), (True, "has2", ("?L",))],
            [("declared", ("?R",))])]


def cmd_p4():
    rng = random.Random(20261212)
    rels, O_, A = p4_rules()
    worlds = []
    for t in range(50):
        els = list(range(6)); k = rng.choice([2, 3])
        cls = {e: rng.randrange(k) for e in els}
        W = T.Facts()
        for a in els:
            for b in els:
                if cls[a] == cls[b]:
                    W.add("cc", (a, b))
        for r in rels:
            for _ in range(rng.randint(2, 6)):
                W.add(r, (rng.choice(els), rng.choice(els)))
        worlds.append(W)
    ref = []
    for W in worlds:
        WO = E.copy_facts(W); E.run(O_, WO)
        ref.append({(r, a, b) for r in rels for a, b in WO.by.get("eq_" + r, ())})
    SF0 = p4_struct(O_)
    cells = {}
    for k in range(0, 4):
        for S in itertools.combinations("RFL", k):
            S = set(S)
            key = "".join(sorted(S)) or "∅"
            Rr, Ff, Ll = "R" in S, "F" in S, "L" in S
            rt = reify3_rule if Ff else (lambda *r: r)
            rf = reify3_facts if Ff else E.copy_facts
            rules = [rt(*a) for a in (A if Rr else O_)]
            meta = [rt(*m) for m in P4_META]
            reset(); same = 0; t0 = time.time(); last = None
            for W, p in zip(worlds, ref):
                st = rf(W)
                if Ll:
                    for f, ss in rf(SF0).by.items():
                        for xs in ss:
                            st.add(f, xs)
                    E.run(meta, st)
                elif Rr:
                    for r in rels:
                        for f, ss in rf(T.Facts([("declared", (r,))])).by.items():
                            for xs in ss:
                                st.add(f, xs)
                E.run(rules, st)
                if Rr:
                    got = unreify3(st, "eq3") if Ff else set(st.by.get("eq3", ()))
                else:
                    got = set()
                    for r in rels:
                        for ab in (unreify3(st, "eq_" + r) if Ff else set(st.by.get("eq_" + r, ()))):
                            got.add((r,) + tuple(ab))
                same += got == p; last = st
            steps = dict(COUNT)
            orig_in = O_ if (Ll and Rr) else []
            sig_L = len(rules) + len(orig_in) + (len(meta) if Ll else 0)
            sig_S = E.sentences(rules) + E.sentences([rt(*o) for o in orig_in]) + (E.sentences(meta) if Ll else 0)
            nD = 0 if Ll else (3 * (3 if Ff else 1) if Rr else 0)
            if Ll and Rr:
                pass
            cells[key] = dict(same_worlds=same, worlds=len(worlds), sigma=dict(L=sig_L, S=sig_S, D=nD, W=len(S), F=(nr(last) if Ff else nf(last)) if last else 0),
                              seconds=round(time.time() - t0, 1), steps=steps, eq_facts_total=sum(len(p) for p in ref))
            print(key, cells[key])
    dump("p4_cells", dict(cells=cells, struct_facts=nf(SF0)))


# ---------------------------------------------------------------- P1
def p1_struct(placed_rules):
    F = T.Facts()
    for name, prem, _ in placed_rules:
        for i, (_, rel, args) in enumerate(prem):
            p = ("p", name, i)
            F.add("pre", (p, name)); F.add("pre_idx", (p, i)); F.add("rel", (p, rel))
            for j, a in enumerate(args[:2]):
                F.add(f"a{j}", (p, a))
    return F


P1_META = [("hasanc", [(False, "pre", ("?p", "?L")), (False, "rel", ("?p", "r_ancestor"))], [("hasanc", ("?L",))]),
           ("end_decl", [(False, "pre", ("?q", "?L")), (False, "pre_idx", ("?q", 2)), (False, "rel", ("?q", "position")), (False, "a1", ("?q", "?c")),
                         (False, "pre", ("?r", "?L")), (False, "pre_idx", ("?r", 4)), (False, "rel", ("?r", "?E")), (True, "hasanc", ("?L",))],
            [("end_rel", ("?c", "?E"))])]


def cmd_p1():
    TT, O, V = R.load()
    allrules = T.law_rules(O)
    placed = [(lid, l) for lid, l in allrules if lid in R.PLACED9]
    assert len(placed) == 9
    rest = [(lid, l) for lid, l in allrules if lid not in R.PLACED9]
    F = T.Facts(TT.syntax_facts()); T.evaluate(rest, F, V)
    rel_used = sorted({T.atom(f)[1] for _, l in placed for f in l["assume"]} | {"r_placed"})
    base_rels = [r for r in rel_used if r != "r_placed"]
    FS = T.Facts([(r, xs) for r in base_rels for xs in F.by.get(r, ())])
    RR = {lid: E.to_rule(lid, l, V) for lid, l in placed}
    orig = [RR[x] for x in R.PLACED9]
    mod3 = [RR[f"placed_by_mod_{s}"] for s in ("from", "to", "new")]
    up3 = [RR[f"placed_by_mod_up_{s}"] for s in ("from", "to", "new")]
    pos_end = [("from", "r_end_from"), ("to", "r_end_to"), ("new", "r_end_new_kind")]
    (mP, mH), _ = R.generalize(mod3, pos_end)
    (uP, uH), _ = R.generalize(up3, pos_end)
    rulesA = [RR["placed_root"], ("placed_mod", mP, mH), ("placed_mod_up", uP, uH), RR["placed_by_form"], RR["placed_by_parent"]]
    declA = [("end_rel", (p, e)) for p, e in pos_end]
    SF0 = p1_struct(orig)
    rng = random.Random(20261212)
    arity = {r: (len(next(iter(FS.by[r]))) if FS.by.get(r) else 2) for r in base_rels}
    allvals = sorted({x for r in base_rels for xs in FS.by.get(r, ()) for x in xs}, key=repr)
    worlds = [[]]
    for _ in range(4):
        worlds.append([(r, tuple(rng.choice(allvals) for _ in range(arity[r]))) for r in [rng.choice(base_rels) for _ in range(rng.randint(1, 5))]])
    def world(extra):
        W = T.Facts([(r, xs) for r in base_rels for xs in FS.by.get(r, ())])
        for r, xs in extra:
            W.add(r, xs)
        return W
    ref = []
    for ex in worlds:
        W2 = E.copy_facts(world(ex)); T.evaluate(placed, W2, V); ref.append(set(W2.by.get("r_placed", ())))
    forms = {}
    for gen in (False, True):
        for Ff in (False, True):
            for Ll in (False, True):
                rt = reify3_rule if Ff else (lambda *r: r)
                rf = reify3_facts if Ff else E.copy_facts
                rules = [rt(*r) for r in (rulesA if gen else orig)]
                meta = [rt(*m) for m in P1_META]
                reset(); t0 = time.time(); same = 0; last = None
                for ex, p in zip(worlds, ref):
                    st = rf(world(ex))
                    if Ll:
                        for f, ss in rf(SF0).by.items():
                            for xs in ss:
                                st.add(f, xs)
                        E.run(meta, st)
                    elif gen:
                        for f, ss in rf(T.Facts(declA)).by.items():
                            for xs in ss:
                                st.add(f, xs)
                    E.run(rules, st)
                    got = unreify3(st, "r_placed") if Ff else set(st.by.get("r_placed", ()))
                    same += got == p; last = st
                steps = dict(COUNT)
                orig_in = orig if (Ll and gen) else []
                sig_L = len(rules) + len(orig_in) + (len(meta) if Ll else 0)
                sig_S = E.sentences(rules) + E.sentences([rt(*o) for o in orig_in]) + (E.sentences(meta) if Ll else 0)
                nD = 0 if Ll else ((9 if Ff else 3) if gen else 0)
                key = f"{'RP' if gen else '-'}{'F' if Ff else ''}{'L' if Ll else ''}"
                forms[key] = dict(same_worlds=same, worlds=len(worlds), sigma=dict(L=sig_L, S=sig_S, D=nD, F=(nr(last) if Ff else nf(last))),
                                  seconds=round(time.time() - t0, 1), steps=steps, r_placed=len(ref[0]))
                print(key, forms[key], flush=True)
    dump("p1_forms", dict(forms=forms, struct_facts=nf(SF0)))


# ---------------------------------------------------------------- P3
def p3_universal():
    w, ex, l, R_, S_, T_ = "?w", "?ex", "?l", "?R", "?S", "?T"
    x, y, z = "?x", "?y", "?z"
    return [
        ("u_incl", [(False, "world", (w, ex)), (False, "incl", (l, R_, S_)), (True, "same", (l, ex)), (False, "holds", (w, R_, x, y))], [("holds", (w, S_, x, y))]),
        ("u_comp", [(False, "world", (w, ex)), (False, "comp", (l, R_, S_, T_)), (True, "same", (l, ex)), (False, "holds", (w, R_, x, z)), (False, "holds", (w, S_, z, y))], [("holds", (w, T_, x, y))]),
        ("seed_incl", [(False, "world", (w, l)), (False, "incl", (l, R_, S_))], [("holds", (w, R_, "ca", "cb"))]),
        ("seed_comp", [(False, "world", (w, l)), (False, "comp", (l, R_, S_, T_))], [("holds", (w, R_, "ca", "cz")), ("holds", (w, S_, "cz", "cb"))]),
        ("thm_incl", [(False, "world", (w, l)), (False, "incl", (l, R_, S_)), (False, "holds", (w, S_, "ca", "cb"))], [("thm", (l,))]),
        ("thm_comp", [(False, "world", (w, l)), (False, "comp", (l, R_, S_, T_)), (False, "holds", (w, T_, "ca", "cb"))], [("thm", (l,))]),
    ]


def p3_meta():
    out = list(R.META0)
    for name, prem, heads in R.META1:
        if name == "incl":
            heads = [("incl", ("?L", "?R", "?S"))]
        else:
            heads = [("comp", ("?L", "?R", "?S", "?T"))]
        out.append((name, prem, heads))
    return out


def extend_gamma(O, V):
    """Γ1: 46 本に、導ける包含（推移）と、導く関係を広げた合成を足した O を返す。"""
    import copy
    O2 = copy.deepcopy(O)
    laws = dict(T.law_rules(O2))
    sh = {lid: R.py_shape(l, V) for lid, l in laws.items()}
    inc = {}
    for lid, l in laws.items():
        if sh[lid] == "incl":
            inc.setdefault(T.atom(l["assume"][0])[1], set()).add(T.atom(l["derive"][0])[1])
    direct = {(a, b) for a in inc for b in inc[a]}
    names = set(inc) | {b for a in inc for b in inc[a]}
    reach = {(a, b) for a in names for b in names if a != b and any(True for _ in [0]) and False}
    # 推移閉包
    clo = set(direct)
    ch = True
    while ch:
        ch = False
        for (a, b) in list(clo):
            for (c, d) in list(clo):
                if b == c and a != d and (a, d) not in clo:
                    clo.add((a, d)); ch = True
    tmpl = next(l for lid, l in laws.items() if sh[lid] == "incl")
    n = 0
    for a, c in sorted(clo - direct):
        l = copy.deepcopy(tmpl)
        l["assume"][0]["is"] = a; l["derive"][0]["is"] = c
        O2["laws"][f"syn_incl_{a}_{c}"] = l; n += 1
    m = 0
    for lid, l in list(laws.items()):
        if sh[lid] == "comp":
            t = T.atom(l["derive"][0])[1]
            for tt in sorted(inc.get(t, ())):
                l2 = copy.deepcopy(l)
                l2["derive"][0]["is"] = tt
                O2["laws"][f"syn_comp_{lid}_{tt}"] = l2; m += 1
    return O2, n, m


def cmd_p3(ext=False):
    X = setup()
    if ext:
        O2, n_i, n_c = extend_gamma(X["O"], X["V"])
        X["O"] = O2
        laws2 = T.law_rules(O2)
        X["rules46"] = [E.to_rule(lid, l, X["V"]) for lid, l in laws2 if lid in {x[0] for x in X["rules46"]} or lid.startswith("syn_")]
        X["SF"] = R.struct_facts(O2, X["V"])
        print("synthetic", n_i, n_c, flush=True)
    rules46 = X["rules46"]
    ids = [r[0] for r in rules46]
    laws = {lid: l for lid, l in T.law_rules(X["O"])}
    f1 = [lid for lid in ids if R.py_shape(laws[lid], X["V"]) == "incl"]; f2 = [lid for lid in ids if R.py_shape(laws[lid], X["V"]) == "comp"]
    inc_py, comp_py = R.decls(T, X["O"], f1, f2)
    decl = T.Facts()
    for a, b, lid in inc_py:
        decl.add("incl", (lid, a, b))
    for a, b, c, lid in comp_py:
        decl.add("comp", (lid, a, b, c))
    worlds = T.Facts([("world", (("w", lid), lid)) for lid in ids])
    uni = p3_universal(); meta = p3_meta()
    def orig_status():
        thm = set()
        for name, prem, heads in rules46:
            W = T.Facts(); sk = {}
            for neg, rel, args in prem:
                W.add(rel, tuple(("s" + a if E.isvar(a) else a) for a in args))
            E.run([r for r in rules46 if r[0] != name], W)
            if all(W.has(rel, tuple(("s" + a if E.isvar(a) else a) for a in args)) for rel, args in heads):
                thm.add(name)
        return thm
    reset(); t0 = time.time()
    ref = orig_status()
    st0 = dict(COUNT)
    cells = {"∅": dict(same=True, sigma=dict(L=len(rules46), S=E.sentences(rules46), D=0), steps=st0, theorems=len(ref), seconds=round(time.time() - t0, 1))}
    print("∅", cells["∅"], flush=True)
    def run_form(Rr, Ff, Ll):
        rt = reify3_rule if Ff else (lambda *r: r)
        rf = reify3_facts if Ff else E.copy_facts
        reset(); t0 = time.time()
        if not Rr:
            # 元の形（法則ごとに評価を回す）。{F} は規則と世界の文を事実に直して回す
            thm = set()
            rr = [rt(*r) for r in rules46]
            if Ll:   # 構造の事実とメタ規則は、1 回だけ評価する（宣言は、この形では使わない）
                Ws = rf(T.Facts())
                for f, ss in rf(X["SF"]).by.items():
                    for xs in ss:
                        Ws.add(f, xs)
                E.run([rt(*m) for m in meta], Ws)
            for name, prem, heads in rules46:
                W = T.Facts()
                for neg, rel, args in prem:
                    W.add(rel, tuple(("s" + a if E.isvar(a) else a) for a in args))
                Wf = rf(W)
                E.run([r for r, o in zip(rr, rules46) if o[0] != name], Wf)
                ok = all((("sk", rel) + tuple(("s" + a if E.isvar(a) else a) for a in args) in {sk for sk, r_ in Wf.by.get("fact_verb", ()) if r_ == rel}) if Ff
                         else Wf.has(rel, tuple(("s" + a if E.isvar(a) else a) for a in args)) for rel, args in heads)
                if ok:
                    thm.add(name)
            rules_used = rr; n_decl = 0
            n_rules_sig = len(rr) + (len(meta) if Ll else 0)
            sS = E.sentences(rr) + (E.sentences([rt(*m) for m in meta]) if Ll else 0)
        else:
            st = rf(worlds)
            if Ll:
                for f, ss in rf(X["SF"]).by.items():
                    for xs in ss:
                        st.add(f, xs)
                E.run([rt(*m) for m in meta], st)
                n_decl = 0
            else:
                for f, ss in rf(decl).by.items():
                    for xs in ss:
                        st.add(f, xs)
                n_decl = nr(decl) if Ff else nf(decl)
            rr = [rt(*u) for u in uni]
            E.run(rr, st)
            thm = {t[0] for t in (unreify3(st, "thm") if Ff else st.by.get("thm", ()))}
            n_rules_sig = len(rr) + (len(meta) if Ll else 0) + (len(rules46) if Ll else 0)
            sS = E.sentences(rr) + (E.sentences([rt(*m) for m in meta]) if Ll else 0) + (E.sentences([rt(*o) for o in rules46]) if Ll else 0)
        steps = dict(COUNT)
        return dict(same=thm == ref, theorems=len(thm), sigma=dict(L=n_rules_sig, S=sS, D=n_decl), steps=steps, seconds=round(time.time() - t0, 1))
    for k in range(1, 4):
        for S_ in itertools.combinations("RFL", k):
            key = "".join(sorted(S_))
            cells[key] = run_form("R" in S_, "F" in S_, "L" in S_)
            print(key, cells[key], flush=True)
    dump("p3x_cells" if ext else "p3_cells", dict(cells=cells, laws=len(ids), incl=len(f1), comp=len(f2), synthetic=(n_i, n_c) if ext else None))


if __name__ == "__main__":
    {"p5": cmd_p5, "p2": cmd_p2, "p4": cmd_p4, "p1": cmd_p1, "p3": cmd_p3, "p3x": lambda: cmd_p3(True)}[sys.argv[1]]()
