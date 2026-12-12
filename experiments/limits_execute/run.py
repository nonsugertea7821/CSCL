#!/usr/bin/env python3
"""ADR 0013 の数え上げの限界の洗い直し（README.md の手順）。使い方: python3 -I run.py e1|e2|e3|e4。判定はしない。"""
import copy, itertools, json, sys, time, importlib.util
from collections import Counter, defaultdict
from pathlib import Path
HERE = Path(__file__).resolve().parent
RES = HERE / "results"; RES.mkdir(exist_ok=True)
sys.path.insert(0, str(HERE.parent / "universal_law_measure"))
spec = importlib.util.spec_from_file_location("subsets_run", HERE.parent / "universal_subsets" / "run.py")
SR = importlib.util.module_from_spec(spec); spec.loader.exec_module(SR)
E, R, T = SR.E, SR.R, SR.T


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str))


def core(l, V=None):
    """法則の同一性: 変数の付け替え（出てきた順の番号）を除いて同じ前提・導く文・関係名。"""
    num = {}
    def f2(f):
        return tuple((k, v if k == "is" else num.setdefault(v, len(num)) if isinstance(v, str) and v.startswith("var") else v) for k, v in sorted(f.items()))
    return (tuple(f2(f) for f in l["assume"]), tuple(f2(f) for f in l["derive"]), tuple(map(repr, l.get("require", []))), tuple(map(repr, l.get("govern", []))))


# ---------------------------------------------------------------- E1
def cmd_e1():
    X = SR.setup()
    O, V = X["O"], X["V"]
    laws = dict(T.law_rules(O))
    ids46 = [r[0] for r in X["rules46"]]
    inc_py, comp_py = R.decls(T, O, [l for l in ids46 if R.py_shape(laws[l], V) == "incl"], [l for l in ids46 if R.py_shape(laws[l], V) == "comp"])
    tmpl_i = next(laws[l] for l in ids46 if R.py_shape(laws[l], V) == "incl")
    tmpl_c = next(laws[l] for l in ids46 if R.py_shape(laws[l], V) == "comp")
    gen = {}
    # 全称法則（包含: R(x,y) ⊢ S(x,y)、合成: R(x,z)・S(z,y) ⊢ T(x,y)）に、宣言を代入して、law_rule を作る
    for a, b, lid in inc_py:
        l = copy.deepcopy(tmpl_i); l["assume"][0]["is"] = a; l["derive"][0]["is"] = b; gen["g_" + lid] = l
    for a, b, c, lid in comp_py:
        l = copy.deepcopy(tmpl_c); l["assume"][0]["is"] = a; l["assume"][1]["is"] = b; l["derive"][0]["is"] = c; gen["g_" + lid] = l
    same_laws = sum(1 for lid in ids46 if core(gen["g_" + lid]) == core(laws[lid]))
    W = T.Facts([(r, xs) for r, s in X["W0"].by.items() for xs in s])
    SR.reset(); t0 = time.time()
    T.evaluate(list(gen.items()), W, V)
    steps = dict(SR.COUNT)
    got = {h: set(W.by.get(h, ())) for h in X["only46"]}
    same = all(got[h] == X["expect"][h] for h in X["only46"])
    out = dict(generated=len(gen), generated_equal_original=same_laws, closure_equal=same, derived=sum(len(v) for v in got.values()), relations=len(X["only46"]),
               steps=steps, seconds=round(time.time() - t0, 1), world_facts=SR.nf(X["W0"]))
    dump("e1", out); print(out)


# ---------------------------------------------------------------- E2
def sig(l, V):
    """型の署名: 前提・導く文の並びで、関係名を ``REL`` にし、変数を出てきた順に番号にしたもの。定数の引数と、否定・at は残す。"""
    num = {}
    def arg(a):
        if a in V:
            return num.setdefault(a, len(num))
        return ("const", a)
    def atom(f):
        neg, rel, args = T.atom(f)
        return (bool(neg), bool(f.get("at")), "REL", tuple(arg(a) for a in args))
    return (tuple(atom(f) for f in l["assume"]), tuple(atom(f) for f in l["derive"]), len(l.get("require", [])), len(l.get("govern", [])))


def cmd_e2():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    groups = defaultdict(list)
    for lid, l in laws:
        groups[sig(l, V)].append(lid)
    sizes = sorted((len(v) for v in groups.values()), reverse=True)
    sh = {lid: R.py_shape(l, V) for lid, l in laws}
    incl = sorted(l for l, s in sh.items() if s == "incl"); comp = sorted(l for l, s in sh.items() if s == "comp")
    fam = [v for v in groups.values() if len(v) >= 2]
    top = sorted(groups.items(), key=lambda kv: -len(kv[1]))[:12]
    out = dict(laws=len(laws), signatures=len(groups), sizes_top=sizes[:15], singleton_signatures=sum(1 for s in sizes if s == 1),
               laws_in_families_ge2=sum(len(v) for v in fam), families_ge2=len(fam), incl=len(incl), comp=len(comp),
               covered_by_incl_comp=len(incl) + len(comp),
               top=[dict(size=len(v), example=v[:3], premises=len(k[0]), neg=[a[0] for a in k[0]], derive=len(k[1]), require=k[2]) for k, v in top])
    dump("e2", out); print(json.dumps({k: v for k, v in out.items() if k != "top"}, ensure_ascii=False)); 
    for t in out["top"]: print(t)


# ---------------------------------------------------------------- E3
def cmd_e3():
    X = SR.setup()
    O, V = X["O"], X["V"]
    laws = dict(T.law_rules(O))
    ids46 = [r[0] for r in X["rules46"]]
    f1 = [l for l in ids46 if R.py_shape(laws[l], V) == "incl"]; f2 = [l for l in ids46 if R.py_shape(laws[l], V) == "comp"]
    inc_py, comp_py = R.decls(T, O, f1, f2)
    # (a) 直接の計数: 閉じた世界で、法則ごとの当てはめ（前提を満たす束縛）のうち、導く文が f になるものの数
    Fc = E.copy_facts(X["W0"]); E.run(X["rules46"], Fc)
    direct = Counter()
    for name, prem, heads in X["rules46"]:
        for b in E.match(E.order(prem), 0, Fc, {}):
            for rel, args in heads:
                direct[(rel,) + tuple(E.ground(a, b) for a in args)] += 1
    # (b) 全称法則（導出を個体にする頭を足したもの）: 導出の個体 d は、法則の識別子と束縛の組（内容で決まる）
    x, y, z = "?x", "?y", "?z"
    UI = ("u_incl", [(False, "incl", ("?l", "?R", "?S")), (False, "?R", (x, y))], [("?S", (x, y)), ("deriv", (("d", "?l", x, y), ("?S", x, y)))])
    UC = ("u_comp", [(False, "comp", ("?l", "?R", "?S", "?T")), (False, "?R", (x, z)), (False, "?S", (z, y))], [("?T", (x, y)), ("deriv", (("d", "?l", x, z, y), ("?T", x, y)))])
    W = E.copy_facts(X["W0"])
    for a, b, lid in inc_py:
        W.add("incl", (lid, a, b))
    for a, b, c, lid in comp_py:
        W.add("comp", (lid, a, b, c))
    SR.reset(); t0 = time.time()
    E.run([UI, UC], W)
    steps = dict(SR.COUNT)
    cnt = Counter(f for (_, f) in W.by.get("deriv", ()))
    cnt_u = {f: n for f, n in cnt.items()}
    same = {f: n for f, n in direct.items()} == cnt_u
    dist = Counter(direct.values())
    out = dict(facts_with_derivation=len(direct), derivations_total=sum(direct.values()), equal_per_fact=same, distribution_of_counts=sorted(dist.items()),
               max_derivations=max(direct.values()), steps=steps, seconds=round(time.time() - t0, 1))
    dump("e3", out); print(out)


# ---------------------------------------------------------------- E4
def rule_struct(F, rules, V=()):
    for name, prem, heads in rules:
        lid = ("meta", name)
        for i, (neg, rel, args) in enumerate(prem):
            p = ("p", lid, i)
            F.add("pre", (p, lid)); F.add("pre_idx", (p, i)); F.add("rel", (p, rel))
            if neg:
                F.add("negp", (p,))
            for j, a in enumerate(args[:2]):
                F.add(f"a{j}", (p, a))
                if isinstance(a, str) and a.startswith("?"):
                    F.add("isvar", (a,))
        for i, (rel, args) in enumerate(heads):
            h = ("h", lid, i)
            F.add("hd", (h, lid)); F.add("hd_idx", (h, i)); F.add("hrel", (h, rel))
            for j, a in enumerate(args[:2]):
                F.add(f"h{j}", (h, a))
                if isinstance(a, str) and a.startswith("?"):
                    F.add("isvar", (a,))
    return F


def cmd_e4():
    TT, O, V = R.load()
    SF = R.struct_facts(O, V)
    base = T.Facts([(r, xs) for r, s in SF.by.items() for xs in s])
    E.run(R.META0, base); E.run(R.META1, base)
    inc0, comp0 = set(base.by.get("incl", ())), set(base.by.get("comp", ()))
    metas = R.META0 + R.META1
    W = E.copy_facts(SF)
    rule_struct(W, metas)
    SR.reset(); t0 = time.time()
    E.run(R.META0, W); E.run(R.META1, W)
    steps = dict(SR.COUNT)
    inc1, comp1 = set(W.by.get("incl", ())), set(W.by.get("comp", ()))
    meta_ids = {("meta", n) for n, _, _ in metas}
    flags = {f: sorted(n for (m,) in [x for x in W.by.get(f, ())] if m in meta_ids for n in [m[1]]) for f in ("has2", "has3", "hh2", "hasreq", "hasgov")}
    out = dict(laws=len(T.law_rules(O)), meta_rules=len(metas), incl_without_meta=len(inc0), comp_without_meta=len(comp0), incl_with_meta=len(inc1), comp_with_meta=len(comp1),
               incl_equal=inc0 == inc1, comp_equal=comp0 == comp1, meta_recognized_incl=sorted(n for (a,b) in inc1 - inc0 for n in [(a,b)]), meta_recognized_comp=sorted(comp1 - comp0),
               derived_flags_on_meta=flags, struct_facts_before=SR.nf(SF), struct_facts_after=SR.nf(W), steps=steps, seconds=round(time.time() - t0, 1))
    dump("e4", out); print(out)


# ---------------------------------------------------------------- E5
def sig_req(l, V):
    num = {}
    def arg(a):
        return num.setdefault(a, len(num)) if a in V else ("const", a)
    def atom(f):
        neg, rel, args = T.atom(f)
        return (bool(neg), bool(f.get("at")), tuple(arg(a) for a in args))
    return (tuple(atom(f) for f in l["assume"]), tuple(atom(f) for f in l["derive"]), tuple(atom(f) for f in l["require"]), bool(l.get("govern")))


def cmd_e5():
    TT, O, V = R.load()
    laws = [(lid, l) for lid, l in T.law_rules(O) if l.get("require")]
    groups = defaultdict(list)
    for lid, l in laws:
        groups[sig_req(l, V)].append(lid)
    sizes = sorted((len(v) for v in groups.values()), reverse=True)
    out = dict(constraint_laws=len(laws), signatures=len(groups), sizes=sizes, singleton=sum(1 for s in sizes if s == 1),
               in_families_ge2=sum(s for s in sizes if s >= 2), families_ge2=sum(1 for s in sizes if s >= 2),
               top=[dict(size=len(v), laws=v[:4]) for k, v in sorted(groups.items(), key=lambda kv: -len(kv[1]))[:10]])
    dump("e5", out); print(json.dumps(out, ensure_ascii=False)[:1500])


# ---------------------------------------------------------------- E6
def cmd_e6():
    import random
    NW = 2000
    # P1
    TT, O, V = R.load()
    allrules = T.law_rules(O)
    placed = [(lid, l) for lid, l in allrules if lid in R.PLACED9]
    rest = [(lid, l) for lid, l in allrules if lid not in R.PLACED9]
    F = T.Facts(TT.syntax_facts()); T.evaluate(rest, F, V)
    rel_used = sorted({T.atom(f)[1] for _, l in placed for f in l["assume"]} | {"r_placed"})
    base_rels = [r for r in rel_used if r != "r_placed"]
    FS = T.Facts([(r, xs) for r in base_rels for xs in F.by.get(r, ())])
    RR = {lid: E.to_rule(lid, l, V) for lid, l in placed}
    pos_end = [("from", "r_end_from"), ("to", "r_end_to"), ("new", "r_end_new_kind")]
    (mP, mH), _ = R.generalize([RR[f"placed_by_mod_{s}"] for s in ("from", "to", "new")], pos_end)
    (uP, uH), _ = R.generalize([RR[f"placed_by_mod_up_{s}"] for s in ("from", "to", "new")], pos_end)
    A = [RR["placed_root"], ("placed_mod", mP, mH), ("placed_mod_up", uP, uH), RR["placed_by_form"], RR["placed_by_parent"]]
    orig = [RR[x] for x in R.PLACED9]
    declA = [("end_rel", (p, e)) for p, e in pos_end]
    rng = random.Random(20261212)
    arity = {r: (len(next(iter(FS.by[r]))) if FS.by.get(r) else 2) for r in base_rels}
    allvals = sorted({x for r in base_rels for xs in FS.by.get(r, ()) for x in xs}, key=repr)
    same = changed = 0
    w0 = None
    t0 = time.time()
    for t in range(NW):
        W = T.Facts([(r, xs) for r in base_rels for xs in FS.by.get(r, ())])
        for _ in range(rng.randint(1, 5)):
            r = rng.choice(base_rels); W.add(r, tuple(rng.choice(allvals) for _ in range(arity[r])))
        Wo = E.copy_facts(W); E.run(orig, Wo)
        Wa = E.copy_facts(W)
        for r, xs in declA:
            Wa.add(r, xs)
        E.run(A, Wa)
        a, b = set(Wo.by.get("r_placed", ())), set(Wa.by.get("r_placed", ()))
        same += a == b
        if w0 is None:
            w0 = a
        changed += a != w0
    p1 = dict(worlds=NW, same=same, differ_from_first_world=changed, seconds=round(time.time() - t0, 1))
    # P4
    rels, O_, A4 = SR.p4_rules()
    same4 = 0; n4 = 0
    t0 = time.time()
    for t in range(NW):
        els = list(range(6)); k = rng.choice([2, 3])
        cls = {e: rng.randrange(k) for e in els}
        W = T.Facts()
        for a_ in els:
            for b_ in els:
                if cls[a_] == cls[b_]:
                    W.add("cc", (a_, b_))
        for r in rels:
            for _ in range(rng.randint(2, 6)):
                W.add(r, (rng.choice(els), rng.choice(els)))
        Wo = E.copy_facts(W); E.run(O_, Wo)
        Wa = E.copy_facts(W)
        for r in rels:
            Wa.add("declared", (r,))
        E.run(A4, Wa)
        so = {(r, a_, b_) for r in rels for a_, b_ in Wo.by.get("eq_" + r, ())}
        sa = {tuple(xs) for xs in Wa.by.get("eq3", ())}
        same4 += so == sa; n4 += len(so)
    p4 = dict(worlds=NW, same=same4, eq_facts_total=n4, seconds=round(time.time() - t0, 1))
    out = dict(p1=p1, p4=p4)
    dump("e6", out); print(out)


def cmd_e5b():
    """E5 の追加: 型検査器の判定（classify）の 14 本と、外の 40 本の署名の分布。"""
    TT, O, V = R.load()
    cons = [(lid, l) for lid, l in T.law_rules(O) if l["require"] and not l["derive"]]
    cls = {lid: R.classify(l, V) for lid, l in cons}
    groups = defaultdict(list)
    for lid, l in cons:
        groups[sig_req(l, V)].append(lid)
    inn = {lid for lid, c in cls.items() if c}
    out14 = [len([x for x in v if x in inn]) for v in groups.values() if any(x in inn for x in v)]
    outside = [lid for lid, _ in cons if lid not in inn]
    g40 = defaultdict(list)
    for lid, l in cons:
        if lid not in inn:
            g40[sig_req(l, V)].append(lid)
    sizes40 = sorted((len(v) for v in g40.values()), reverse=True)
    mixed = sum(1 for v in groups.values() if any(x in inn for x in v) and any(x not in inn for x in v))
    out = dict(laws=len(cons), classified=len(inn), signatures_of_classified=len(out14), sizes_classified=sorted(out14, reverse=True),
               outside=len(outside), signatures_of_outside=len(g40), sizes_outside=sizes40, signatures_shared_between_inside_and_outside=mixed)
    dump("e5b", out); print(out)


# ---------------------------------------------------------------- E7
def dom_of(x):
    return x.split(".", 1)[0] if "." in x else "signature"


def cmd_e7():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    F = T.Facts(TT.syntax_facts()); T.evaluate(laws, F, V)
    placed = sorted(x for (x,) in F.by["r_placed"])
    parent = {a: b for a, b in F.by.get("r_parent", ())}
    roots = sorted(x for (x,) in F.by.get("r_root", ()))
    doms = Counter(dom_of(x) for x in placed)
    # (a) 配置の関数か: r_placed は 1 引数の事実で、すべての要素に同じ値（真）。領域の数が 1 のときだけ、配置の関数
    # (b) 継承の規則: dom(x) = 宣言があればそれ、なければ dom(parent(x))
    decl = {x: dom_of(x) for x in placed if x in roots or x not in parent or dom_of(parent[x]) != dom_of(x)}
    def derive(x, seen=()):
        if x in decl:
            return decl[x]
        return derive(parent[x], seen + (x,))
    ok = sum(1 for x in placed if derive(x) == dom_of(x))
    # (c) 親の領域 → 子の領域の集合
    ch = defaultdict(set)
    for x in placed:
        if x in parent:
            ch[dom_of(parent[x])].add(dom_of(x))
    out = dict(placed=len(placed), domains=len(doms), per_domain=dict(doms), roots=len(roots), roots_placed=sum(1 for r in roots if r in set(placed)),
               declarations=len(decl), derived_equal=ok, parent_edges=len(parent),
               edges_with_domain_change=sum(1 for x in placed if x in parent and dom_of(parent[x]) != dom_of(x)),
               child_domains_per_parent_domain={k: sorted(v) for k, v in ch.items()})
    dump("e7", out); print(json.dumps(out, ensure_ascii=False))


# ---------------------------------------------------------------- E10
import inspect, difflib


def _depth(t):
    return 1 + max((_depth(x) for x in t), default=0) if isinstance(t, tuple) else 0


def make_evaluate_sk():
    """型検査器の `_match` と `evaluate` を、項（tuple）を置ける形に直した版。変更は 2 か所: (1) 前提の位置の項の変数の置き換え、(2) 導く文の位置の項の変数の置き換え。"""
    src_m, src_e = inspect.getsource(T._match), inspect.getsource(T.evaluate)
    a1 = "pat = tuple(b.get(a) if a in V else a for a in args)"
    a2 = "heads = lambda cs, b, outs: [(rel, tuple(b.get(a, a) if a in V else a for a in args)) for rel, args in outs]"
    assert src_m.count(a1) == 1 and src_e.count(a2) == 1
    new_m = src_m.replace(a1, "pat = tuple(_g(a, b, V) for a in args)").replace("_match(", "_match_sk(")
    new_e = src_e.replace(a2, "heads = lambda cs, b, outs: [(rel, tuple(_gh(a, b, V) for a in args)) for rel, args in outs]").replace("_match(", "_match_sk(")
    ns = dict(T.__dict__)
    ns["_g"] = lambda a, b, V: tuple(ns["_g"](x, b, V) for x in a) if isinstance(a, tuple) else (b.get(a) if a in V else a)
    ns["_gh"] = lambda a, b, V: tuple(ns["_gh"](x, b, V) for x in a) if isinstance(a, tuple) else (b.get(a, a) if a in V else a)
    exec(new_m, ns); exec(new_e, ns)
    diff = "".join(difflib.unified_diff(src_m.splitlines(1), new_m.splitlines(1), "_match", "_match_sk", n=0)) + "".join(difflib.unified_diff(src_e.splitlines(1), new_e.splitlines(1), "evaluate", "evaluate_sk", n=0))
    return ns["evaluate"], diff


def atom_dict(neg, rel, args):
    assert len(args) <= 2, (rel, args)
    f = {"is": rel}
    for k, a in zip(("from", "to"), args):
        f[k] = a
    if neg:
        f["neg"] = True
    return f


def to_law(name, prem, heads):
    return (name, dict(kind="law_rule", assume=[atom_dict(*a) for a in prem], derive=[atom_dict(False, r, a) for r, a in heads], require=[], govern=[]))


def build_form(S, X):
    """SR.cell と同じ規則・世界を作る（実行はしない）。S ⊆ {R, F, L}。戻り値: (規則, 世界, 元の形に戻す関数)。"""
    Rr, Ff, Ll = "R" in S, "F" in S, "L" in S
    orig = X["rules46"]; univ = [SR.INCL_U, SR.COMP_U]; meta = SR.meta_rules()
    rt = (lambda r: E.reify_rule(*r)) if Ff else (lambda r: r)
    store = E.reify_facts(X["W0"]) if Ff else E.copy_facts(X["W0"])
    rules = []
    if Ll:
        SF = E.reify_facts(X["SF"]) if Ff else E.copy_facts(X["SF"])
        for f in SF.by:
            for xs in SF.by[f]:
                store.add(f, xs)
        rules += [rt(m) for m in meta]
    elif Rr:
        D = E.reify_facts(X["decl"]) if Ff else X["decl"]
        for f in D.by:
            for xs in D.by[f]:
                store.add(f, xs)
    rules += [rt(u) for u in univ] if Rr else [rt(o) for o in orig]
    return rules, store


def cmd_e10():
    X = SR.setup()
    evaluate_sk, diff = make_evaluate_sk()
    (RES / "e10_patch.diff").write_text(diff)
    out = dict(patch_lines=len(diff.splitlines()))
    forms = [("F",), ("R", "F"), ("F", "L"), ("R", "F", "L")]
    for S in forms:
        key = "".join(S)
        rules, store = build_form(set(S), X)
        if any(a[1] == "?R" or (isinstance(a[1], str) and a[1].startswith("?")) for _, p, h in rules for a in p):
            pass
        V = {a for _, p, h in rules for _, rel, args in p for a in (rel, *args) if isinstance(a, str) and a.startswith("?")} | \
            {a for _, p, h in rules for rel, args in h for a in args if isinstance(a, str) and a.startswith("?")} | \
            {x for _, p, h in rules for rel, args in h for a in args if isinstance(a, tuple) for x in a if isinstance(x, str) and x.startswith("?")} | \
            {x for _, p, h in rules for _, rel, args in p for a in args if isinstance(a, tuple) for x in a if isinstance(x, str) and x.startswith("?")}
        laws = [to_law(*r) for r in rules]
        res = dict(rules=len(laws), vars=len(V), world_sentences=SR.nr(store))
        W = T.Facts([(r, xs) for r, s in store.by.items() for xs in s])
        SR.reset(); t0 = time.time()
        evaluate_sk(list(laws), W, V)
        res["steps"] = dict(SR.COUNT); res["seconds"] = round(time.time() - t0, 1)
        got = {h: E.unreify(W, h) for h in X["only46"]}
        res["closure_equal"] = all(got[h] == X["expect"][h] for h in X["only46"])
        res["derived"] = sum(len(v) for v in got.values())
        sks = {x for r, s in W.by.items() for xs in s for x in xs if isinstance(x, tuple)}
        res["sk_individuals"] = len(sks); res["sk_depth_max"] = max((_depth(t) for t in sks), default=0)
        res["sk_depth_in_rules"] = max((_depth(a) for _, p, h in rules for r_, args in h for a in args), default=0)
        # (d) 変更前の T.evaluate に同じ規則を渡す（300 秒で打ち切る）
        import signal
        def _to(*a): raise TimeoutError("300 秒で打ち切り")
        signal.signal(signal.SIGALRM, _to); signal.alarm(300)
        W2 = T.Facts([(r, xs) for r, s in store.by.items() for xs in s]); t1 = time.time()
        try:
            T.evaluate(list(laws), W2, V)
            res["original_T_evaluate"] = "実行できた"
            res["original_T_evaluate_derived_equal"] = all(E.unreify(W2, h) == X["expect"][h] for h in X["only46"])
        except Exception as e:
            res["original_T_evaluate"] = f"{type(e).__name__}: {str(e)[:120]}"
        finally:
            signal.alarm(0)
        res["original_T_evaluate_seconds"] = round(time.time() - t1, 1)
        out[key] = res; print(key, res, flush=True)
        dump("e10", out)
    dump("e10", out)


if __name__ == "__main__":
    {"e1": cmd_e1, "e2": cmd_e2, "e3": cmd_e3, "e4": cmd_e4, "e5": cmd_e5, "e5b": cmd_e5b, "e6": cmd_e6, "e7": cmd_e7, "e10": cmd_e10}[sys.argv[1]]()
