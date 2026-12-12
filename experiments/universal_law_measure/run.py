#!/usr/bin/env python3
"""全称法則の規模の測定（README.md の手順 1〜4）。使い方: python3 -I run.py p1 | p2 | c | p3p4 | all。判定はしない。"""
import collections, json, random, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import engine as E
T = E.T
RES = HERE / "results"; RES.mkdir(exist_ok=True)


def load():
    TT, O, Dm = T.build()
    return TT, O, T.variables(O)


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str), encoding="utf-8")


def n_facts(F):
    return sum(len(v) for v in F.by.values())


def n_reified(F):
    return sum(1 + len(xs) for v in F.by.values() for xs in v)


# ---------------------------------------------------------------- P1 配置
PLACED9 = ["placed_root", "placed_by_mod_from", "placed_by_mod_to", "placed_by_mod_new", "placed_by_mod_up_from", "placed_by_mod_up_to",
           "placed_by_mod_up_new", "placed_by_form", "placed_by_parent"]


def generalize(rules3, pos_rel):
    """位置ごとの 3 本の規則（名前, 前提, 導く文）から、位置 ?p と端の関係 ?E を変数にした 1 本を作る。3 本が同じ規則になることを確かめる。"""
    outs = []
    for (name, prem, heads), (p, end) in zip(rules3, pos_rel):
        np = []
        for neg, rel, args in prem:
            if rel == end:
                rel = "?E"
            args = tuple("?p" if a == p else a for a in args)
            np.append((neg, rel, args))
        np.append((False, "end_rel", ("?p", "?E")))
        outs.append((np, heads))
    ref = outs[0]
    same = all(sorted(map(repr, o[0])) == sorted(map(repr, ref[0])) and o[1] == ref[1] for o in outs)
    return ref, same


NB = 20   # 案 B の摂動の世界の数（1 世界 約 16 秒のため。README の「手順の追加の記録」）


def cmd_p1():
    TT, O, V = load()
    allrules = T.law_rules(O)
    placed = [(lid, l) for lid, l in allrules if lid in PLACED9]
    assert len(placed) == 9
    users = [lid for lid, l in allrules if any(T.atom(f)[1] == "r_placed" for f in l["assume"]) and lid not in PLACED9]
    rest = [(lid, l) for lid, l in allrules if lid not in PLACED9]
    F = T.Facts(TT.syntax_facts()); T.evaluate(rest, F, V)
    rel_used = sorted({T.atom(f)[1] for _, l in placed for f in l["assume"]} | {"r_placed"})
    base_rels = [r for r in rel_used if r != "r_placed"]
    FS = T.Facts([(r, xs) for r in base_rels for xs in F.by.get(r, ())])
    R = {lid: E.to_rule(lid, l, V) for lid, l in placed}
    cl = lambda n: R[n]
    # 案 A
    mod3 = [cl(f"placed_by_mod_{s}") for s in ("from", "to", "new")]
    up3 = [cl(f"placed_by_mod_up_{s}") for s in ("from", "to", "new")]
    pos_end = [("from", "r_end_from"), ("to", "r_end_to"), ("new", "r_end_new_kind")]
    (modA_prem, modA_h), ok1 = generalize(mod3, pos_end)
    (upA_prem, upA_h), ok2 = generalize(up3, pos_end)
    rulesA = [cl("placed_root"), ("placed_mod", modA_prem, modA_h), ("placed_mod_up", upA_prem, upA_h), cl("placed_by_form"), cl("placed_by_parent")]
    declA = [("end_rel", (p, e)) for p, e in pos_end]
    rulesB = [E.reify_rule(*r) for r in rulesA]
    declB = [x for x in declA]
    rulesO = [(n, p, h) for n, p, h in (cl(x) for x in PLACED9)]

    def world(extra=()):
        W = T.Facts([(r, xs) for r in base_rels for xs in FS.by.get(r, ())])
        for r, xs in extra:
            W.add(r, xs)
        return W

    def run_orig(W):
        W2 = E.copy_facts(W)
        T.evaluate(placed, W2, V)
        return set(W2.by.get("r_placed", ()))

    def run_A(W):
        W2 = E.copy_facts(W)
        for r, xs in declA:
            W2.add(r, xs)
        E.run(rulesA, W2)
        return set(W2.by.get("r_placed", ()))

    def run_B(W):
        W2 = E.copy_facts(W)
        for r, xs in declA:
            W2.add(r, xs)
        Rf = E.reify_facts(W2)
        E.run(rulesB, Rf)
        return E.unreify(Rf, "r_placed")

    w0 = world()
    o, a, b = run_orig(w0), run_A(w0), run_B(w0)
    rng = random.Random(20261212)
    arity = {r: (len(next(iter(FS.by[r]))) if FS.by.get(r) else 2) for r in base_rels}
    allvals = sorted({x for r in base_rels for xs in FS.by.get(r, ()) for x in xs}, key=repr)
    agree_A = agree_B = 0
    changed = 0
    for t in range(200):
        extra = []
        for _ in range(rng.randint(1, 5)):
            r = rng.choice(base_rels)
            extra.append((r, tuple(rng.choice(allvals) for _ in range(arity[r]))))
        W = world(extra)
        oo, aa = run_orig(W), run_A(W)
        agree_A += oo == aa; changed += oo != o
        if t < NB:
            agree_B += oo == run_B(W)
    # σ
    sig = {
        "O": dict(L=9, S=E.sentences(rulesO), D=0, W=0, F=n_facts(F)),
        "A": dict(L=5, S=E.sentences(rulesA), D=len(declA), W=1, F=n_facts(F)),
        "B": dict(L=5, S=E.sentences(rulesB), D=sum(1 + len(xs) for r, xs in declB), W=2, F=n_reified(F)),
    }
    out = dict(placed_laws=len(placed), other_laws_using_r_placed=users, generalized_mod_same=ok1, generalized_mod_up_same=ok2,
               r_placed_orig=len(o), r_placed_A=len(a), r_placed_B=len(b), same_A=o == a, same_B=o == b, worlds=200, worlds_B=NB, worlds_agree_A=agree_A, worlds_agree_B=agree_B,
               worlds_where_perturbation_changes_r_placed=changed, base_relations=base_rels, store_facts_closed=n_facts(F), sigma=sig,
               rulesA=[(n, p, h) for n, p, h in rulesA], rulesB_sentences=[(n, len(p) + len(h)) for n, p, h in rulesB])
    dump("p1", out)
    print({k: v for k, v in out.items() if k not in ("rulesA", "rulesB_sentences", "base_relations")})
    return out


# ---------------------------------------------------------------- P2 制約
def classify(l, V):
    """求める文だけを持つ法則を、前提と求める文の変数の使い方の型で分ける。(型, 関係の並び) か None。"""
    A, Q = [T.atom(f) for f in l["assume"]], [T.atom(f) for f in l["require"]]
    if l["derive"] or not Q or any(n for n, _, _ in A):
        return None
    vm, rm = {}, {}
    def v(x):
        return vm.setdefault(x, f"v{len(vm)}") if x in V else None
    def r(x):
        if x == "same":
            return "same"
        return rm.setdefault(x, "RQ"[len(rm)] if len(rm) < 2 else "?")
    try:
        a = [(r(rel), tuple(v(x) for x in args)) for _, rel, args in A]
        q = [(n, r(rel), tuple(v(x) for x in args)) for n, rel, args in Q]
    except Exception:
        return None
    if any(None in args for _, args in a) or any(None in args for _, _, args in q):
        return None
    rels = [x for x in rm]
    key = (tuple(a), tuple(q))
    table = {
        "関数従属": ((("R", ("v0", "v1")), ("R", ("v0", "v2"))), ((False, "same", ("v1", "v2")),)),
        "単射": ((("R", ("v0", "v1")), ("R", ("v2", "v1"))), ((False, "same", ("v0", "v2")),)),
        "反対称": ((("R", ("v0", "v1")), ("R", ("v1", "v0"))), ((False, "same", ("v0", "v1")),)),
        "非対称": ((("R", ("v0", "v1")),), ((True, "R", ("v1", "v0")),)),
        "反射の否定": ((("R", ("v0", "v1")),), ((True, "same", ("v0", "v1")),)),
        "包含の要請": ((("R", ("v0", "v1")),), ((False, "Q", ("v0", "v1")),)),
        "推移の要請": ((("R", ("v0", "v1")), ("R", ("v1", "v2"))), ((False, "R", ("v0", "v2")),)),
    }
    for nm, k in table.items():
        if key == k:
            return nm, rels
    return None


SCHEMA = {
    "関数従属": ([(False, "?O", ("?k", "?a")), (False, "?O", ("?k", "?b"))], [(False, "same", ("?a", "?b"))], ["O"]),
    "単射": ([(False, "?O", ("?x", "?c")), (False, "?O", ("?y", "?c"))], [(False, "same", ("?x", "?y"))], ["O"]),
    "反対称": ([(False, "?O", ("?x", "?y")), (False, "?O", ("?y", "?x"))], [(False, "same", ("?x", "?y"))], ["O"]),
    "非対称": ([(False, "?O", ("?x", "?y"))], [(True, "?O", ("?y", "?x"))], ["O"]),
    "反射の否定": ([(False, "?O", ("?x", "?y"))], [(True, "same", ("?x", "?y"))], ["O"]),
    "包含の要請": ([(False, "?O", ("?x", "?y"))], [(False, "?Q", ("?x", "?y"))], ["O", "Q"]),
    "推移の要請": ([(False, "?O", ("?x", "?y")), (False, "?O", ("?y", "?z"))], [(False, "?O", ("?x", "?z"))], ["O"]),
}


def cmd_p2():
    TT, O, V = load()
    allrules = T.law_rules(O)
    F = T.Facts(TT.syntax_facts()); T.evaluate(allrules, F, V)
    cons = [(lid, l) for lid, l in allrules if l["require"] and not l["derive"]]
    cls = {lid: classify(l, V) for lid, l in cons}
    by = collections.defaultdict(list)
    for lid, c in cls.items():
        by[c[0] if c else "どの型にも当てはまらない"].append(lid)
    matched = [lid for lid, c in cls.items() if c]
    decl = {lid: cls[lid] for lid in matched}
    decls = sorted({(nm, tuple(rels)) for nm, rels in decl.values()})
    rels_inv = sorted({r for nm, rs in decl.values() for r in rs})
    def canon(b_items, l):
        return b_items
    def orig_viol(lid):
        l = O["laws"][lid]
        out = set()
        for b in T.matches(l["assume"], F, V):
            for f in l["require"]:
                if next(T.matches([f], F, V, b), None) is None:
                    out.add(tuple(b[k] for k in sorted(b)))
        return out
    def schema_viol(nm, rels, W):
        prem, reqs, params = SCHEMA[nm]
        pre = [(False, "decl_" + nm, tuple("?" + p for p in params))] + prem
        out = {}
        for b in E.match(E.order(pre), 0, W, {}):
            key = tuple(b["?" + p] for p in params)
            for neg, rel, args in reqs:
                ok = E.holds(W, E.ground(rel, b), tuple(E.ground(a, b) for a in args))
                if ok == neg:
                    out.setdefault(key, set()).add(tuple(b[k] for k in sorted(b) if k not in ("?" + p for p in params)))
        return out
    def per_law_orig(W):
        res = {}
        for lid in matched:
            l = O["laws"][lid]
            s = set()
            for b in T.matches(l["assume"], W, V):
                for f in l["require"]:
                    if next(T.matches([f], W, V, b), None) is None:
                        s.add(tuple(b[k] for k in sorted(b)))
            res[lid] = s
        return res
    def with_decl(W):
        W2 = E.copy_facts(W)
        for nm, rs in decls:
            W2.add("decl_" + nm, tuple(rs))
        return W2
    def compare(W):
        po = per_law_orig(W)
        W2 = with_decl(W)
        eq = True
        for nm, rs in decls:
            sv = schema_viol(nm, rs, W2).get(tuple(rs), set())
            laws = [lid for lid in matched if decl[lid] == (nm, list(rs))]
            # 変数の並び（名前順）が違うので、違反の数と、束縛の値の多重集合を比べる
            ov = set()
            for lid in laws:
                ov |= {tuple(sorted(map(repr, t))) for t in po[lid]}
            sv2 = {tuple(sorted(map(repr, t))) for t in sv}
            eq &= ov == sv2
        return eq, sum(len(s) for s in po.values())
    eq0, nv0 = compare(F)
    rng = random.Random(20261212)
    allvals = sorted({x for r in rels_inv for xs in F.by.get(r, ()) for x in xs}, key=repr)
    agree, with_viol = 0, 0
    for t in range(200):
        W = E.copy_facts(F)
        for _ in range(rng.randint(1, 5)):
            r = rng.choice(rels_inv)
            W.add(r, tuple(rng.choice(allvals) for _ in range(2)))
        eq, nv = compare(W)
        agree += eq; with_viol += nv > 0
    A_laws = {nm: SCHEMA[nm] for nm in {c[0] for c in decl.values()}}
    sigO = dict(L=len(matched), S=sum(len(O["laws"][l]["assume"]) + len(O["laws"][l]["require"]) for l in matched), D=0, W=0, F=n_facts(F))
    sigA = dict(L=len(A_laws), S=sum(len(p) + len(q) for p, q, _ in A_laws.values()), D=len(decls), W=1, F=n_facts(F))
    def refy(p, q):
        c = lambda atoms: sum(1 if r == "same" else (1 if n else 1 + len(a)) for n, r, a in atoms)
        return c(p) + c(q)
    sigB = dict(L=len(A_laws), S=sum(refy(p, q) for p, q, _ in A_laws.values()), D=sum(1 + len(rs) for nm, rs in decls), W=2, F=n_reified(F))
    out = dict(constraint_laws=len(cons), by_type={k: sorted(v) for k, v in by.items()}, type_counts={k: len(v) for k, v in by.items()},
               matched=len(matched), declarations=len(decls), same_on_data=eq0, violations_on_data=nv0, worlds=200, worlds_agree=agree, worlds_with_violation=with_viol,
               sigma={"O": sigO, "A": sigA, "B": sigB})
    dump("p2", out)
    print({k: v for k, v in out.items() if k != "by_type"})
    return out


def decls(T, O, f1, f2):
    inc, comp = [], []
    for lid in f1:
        l = O["laws"][lid]
        inc.append((T.atom(l["assume"][0])[1], T.atom(l["derive"][0])[1], lid))
    for lid in f2:
        l = O["laws"][lid]
        a, b = l["assume"]
        # 前提 R(x, z)・S(z, y) の順（変数の使い方の正規形で、1つ目が x→z、2つ目が z→y）
        comp.append((T.atom(a)[1], T.atom(b)[1], T.atom(l["derive"][0])[1], lid))
    return inc, comp


def close_schema(T, rest, inc, comp, F, V, st):
    """元の evaluate とは別に書く評価。層ごとに、規則と全称法則（宣言の文から読む）を、増えなくなるまで素朴に当てはめる。"""
    for level in sorted(set(st.values())):
        layer = [(compile := T.compile_atoms(l["assume"]), [T.atom(f)[1:] for f in l["derive"] if st[T.atom(f)[1]] == level])
                 for lid, l in rest if any(st[T.atom(f)[1]] == level for f in l["derive"])]
        while True:
            new = []
            for cs, outs in layer:
                for b in list(T._match(cs, 0, F, V, {})):
                    for rel, args in outs:
                        new.append((rel, tuple(b.get(a, a) if a in V else a for a in args)))
            for R, S in inc:   # include(R, S) ∧ R(x, y) → S(x, y)
                if st.get(S) == level:
                    new += [(S, xs) for xs in list(F.by.get(R, ()))]
            for R, S, Tt in comp:   # compose(R, S, T) ∧ R(x, z) ∧ S(z, y) → T(x, y)
                if st.get(Tt) == level:
                    first = collections.defaultdict(list)
                    for (z, y) in F.by.get(S, ()):
                        first[z].append(y)
                    for (x, z) in list(F.by.get(R, ())):
                        new += [(Tt, (x, y)) for y in first.get(z, ())]
            ch = False
            for rel, xs in new:
                ch |= F.add(rel, xs)
            if not ch:
                break



# ---------------------------------------------------------------- P5 案 C
def py_shape(l, V):
    """Python で書いた型の判定（#206 と同じ正規形）。'incl' か 'comp' か None。"""
    A, H = l["assume"], l["derive"]
    if l["require"] or l.get("govern") or len(H) != 1 or any(f.get("neg") or f.get("at") for f in A + H):
        return None
    ar = lambda f: tuple(f[k] for k in ("from", "to") if k in f)
    if len(A) == 1 and len(ar(A[0])) == 2 and len(ar(H[0])) == 2:
        x, y = ar(A[0])
        if x in V and y in V and x != y and ar(H[0]) == (x, y):
            return "incl"
    if len(A) == 2 and all(len(ar(f)) == 2 for f in A + H):
        (x, z), (z2, y), h = ar(A[0]), ar(A[1]), ar(H[0])
        if all(v in V for v in (x, z, y)) and z == z2 and len({x, y, z}) == 3 and h == (x, y):
            return "comp"
    return None


def struct_facts(O, V):
    """法則の構造の事実（README の定義）。全 law_rule の前提・導く文を、2 項の文にする。"""
    F = T.Facts()
    for lid, l in T.law_rules(O):
        for i, f in enumerate(l["assume"]):
            p = ("p", lid, i)
            F.add("pre", (p, lid)); F.add("pre_idx", (p, i))
            neg, rel, args = T.atom(f)
            F.add("rel", (p, rel))
            if neg or f.get("at"):
                F.add("negp", (p,))
            for j, a in enumerate(args):
                F.add(f"a{j}", (p, a))
        for i, f in enumerate(l["derive"]):
            h = ("h", lid, i)
            F.add("hd", (h, lid)); F.add("hd_idx", (h, i))
            neg, rel, args = T.atom(f)
            F.add("hrel", (h, rel))
            for j, a in enumerate(args):
                F.add(f"h{j}", (h, a))
        if l["require"]:
            F.add("hasreq", (lid,))
        if l.get("govern"):
            F.add("hasgov", (lid,))
    for v in V:
        F.add("isvar", (v,))
    return F


META0 = [
    ("has2", [(False, "pre", ("?p", "?L")), (False, "pre_idx", ("?p", 1))], [("has2", ("?L",))]),
    ("has3", [(False, "pre", ("?p", "?L")), (False, "pre_idx", ("?p", 2))], [("has3", ("?L",))]),
    ("hh2", [(False, "hd", ("?h", "?L")), (False, "hd_idx", ("?h", 1))], [("hh2", ("?L",))]),
]
_G = [(True, "hasreq", ("?L",)), (True, "hasgov", ("?L",)), (True, "hh2", ("?L",)),
      (False, "hd", ("?h", "?L")), (False, "hd_idx", ("?h", 0)), (False, "hrel", ("?h", "?S"))]
META1 = [
    ("incl", [(False, "pre", ("?p", "?L")), (False, "pre_idx", ("?p", 0)), (True, "negp", ("?p",)), (False, "rel", ("?p", "?R")),
              (False, "a0", ("?p", "?x")), (False, "a1", ("?p", "?y")), (False, "isvar", ("?x",)), (False, "isvar", ("?y",)), (True, "same", ("?x", "?y")),
              (False, "h0", ("?h", "?x")), (False, "h1", ("?h", "?y")), (True, "has2", ("?L",))] + _G, [("incl", ("?R", "?S"))]),
    ("comp", [(False, "pre", ("?p", "?L")), (False, "pre_idx", ("?p", 0)), (True, "negp", ("?p",)), (False, "rel", ("?p", "?R")),
              (False, "a0", ("?p", "?x")), (False, "a1", ("?p", "?z")),
              (False, "pre", ("?q", "?L")), (False, "pre_idx", ("?q", 1)), (True, "negp", ("?q",)), (False, "rel", ("?q", "?S")),
              (False, "a0", ("?q", "?z")), (False, "a1", ("?q", "?y")),
              (False, "isvar", ("?x",)), (False, "isvar", ("?y",)), (False, "isvar", ("?z",)),
              (True, "same", ("?x", "?z")), (True, "same", ("?z", "?y")), (True, "same", ("?x", "?y")),
              (False, "h0", ("?h", "?x")), (False, "h1", ("?h", "?y")), (True, "has3", ("?L",))] + _G, [("comp", ("?R", "?S", "?T"))]),
]
# comp の導く関係 ?T は hrel(?h, ?T)。incl と同じ _G の ?S を ?T に読み替える
META1[1] = (META1[1][0], [(n, r, tuple("?T" if a == "?S" and r == "hrel" else a for a in args)) for n, r, args in META1[1][1]], META1[1][2])


def cmd_c():
    TT, O, V = load()
    laws = T.law_rules(O)
    shapes = {lid: py_shape(l, V) for lid, l in laws}
    f1 = sorted(l for l, s in shapes.items() if s == "incl"); f2 = sorted(l for l, s in shapes.items() if s == "comp")
    inc_py, comp_py = decls(T, O, f1, f2)
    SF = struct_facts(O, V)
    E.run(META0, SF); E.run(META1, SF)
    inc_c = set(SF.by.get("incl", ())); comp_c = set(SF.by.get("comp", ()))
    inc_p = {(a, b) for a, b, _ in inc_py}; comp_p = {(a, b, c) for a, b, c, _ in comp_py}
    F0 = T.Facts(TT.syntax_facts()); T.evaluate(laws, F0, V)
    st, bad = T.strata(laws)
    drop = set(f1) | set(f2)
    rest = [(lid, l) for lid, l in laws if lid not in drop]
    F1 = T.Facts(TT.syntax_facts())
    close_schema(T, rest, sorted(inc_c), sorted(comp_c), F1, V, st)
    rels = sorted(set(F0.by) | set(F1.by))
    diff = [r for r in rels if F0.by.get(r, set()) != F1.by.get(r, set())]
    n_struct = n_facts(SF)
    of_law = lambda x: (x[1] if isinstance(x, tuple) else x) in drop
    n_struct46 = sum(1 for r, ss in SF.by.items() for xs in ss if of_law(xs[0]))
    univ = 9
    sigC = dict(L=len(META0) + len(META1) + 2, S=E.sentences(META0) + E.sentences(META1) + univ, D=0, W=2, F=n_facts(F1) + n_struct,
                structure_facts_all=n_struct, structure_facts_46=n_struct46)
    out = dict(law_rule=len(laws), incl_py=len(inc_p), comp_py=len(comp_p), incl_by_meta=len(inc_c), comp_by_meta=len(comp_c),
               incl_equal=inc_c == inc_p, comp_equal=comp_c == comp_p, only_py_incl=sorted(inc_p - inc_c), only_meta_incl=sorted(inc_c - inc_p),
               only_py_comp=sorted(comp_p - comp_c), only_meta_comp=sorted(comp_c - comp_p),
               closure_total_orig=n_facts(F0), closure_total_C=n_facts(F1), relations_differing=diff, sigma_C=sigC)
    dump("c", out)
    print({k: v for k, v in out.items()})
    return out


def cmd_p3p4():
    """P3・P4 の σ を、形から数える（実行しない）。P4 の 140 は ADR 0010 の記述（関係ごとに 4 つ、計 140）。"""
    rel_n = 140 // 4
    out = dict(P4=dict(O=dict(L=140), A=dict(L=4, W=1, D=0, note="関係の位置の変数で、関係ごとの 4 つを 4 本にする。関係は全関係に当てはまるので宣言は要らない"),
                       relations=rel_n),
               P3=dict(O=dict(L=0, note="地位の分類は、型検査器の Python の関数（#163）。法則で書いた数は 0")))
    dump("p3p4", out); print(out)
    return out


if __name__ == "__main__":
    c = sys.argv[1] if len(sys.argv) > 1 else "all"
    for name, fn in (("p1", cmd_p1), ("p2", cmd_p2), ("c", cmd_c), ("p3p4", cmd_p3p4)):
        if c in (name, "all"):
            print("==", name); fn()
