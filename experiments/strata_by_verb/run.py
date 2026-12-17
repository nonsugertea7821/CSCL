#!/usr/bin/env python3
"""#244: 動詞ごとの層（README.md の定義）。使い方: python3 -I run.py strata | eval"""
import importlib.util, json, sys, time
from collections import defaultdict
from pathlib import Path
HERE = Path(__file__).resolve().parent
RES = HERE / "results"; RES.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location("limits_run", HERE.parent / "limits_execute" / "run.py")
LR = importlib.util.module_from_spec(spec); spec.loader.exec_module(LR)
SR, E, T = LR.SR, LR.E, LR.T
FREL = ("fact_verb", "fact_from", "fact_to")


def isvar(a):
    return isinstance(a, str) and a.startswith("?")


def var_verbs(p):
    """規則の前提の `fact_verb(?f, 定数)` から、文の個体の変数 ?f → 動詞の定数。"""
    m = {}
    for neg, rel, args in p:
        if rel == "fact_verb" and not neg and len(args) == 2 and isvar(args[0]) and isinstance(args[1], str):
            m[args[0]] = args[1]   # 定数、または変数（動詞を変数で書いた前提）
    return m


def verb_of(rel, args, ctx):
    """F の関係の原子の動詞。第 1 項が文の個体の項 sk(R, …) なら R、変数なら前提の fact_verb(?f, 定数) の定数（無ければ '*'）。F の関係でなければ None。"""
    if rel not in FREL:
        return None
    a0 = args[0] if args else None
    if isinstance(a0, tuple) and a0 and a0[0] == "sk":
        return a0[1]
    if isvar(a0):
        if a0 in ctx:
            return ctx[a0]
        if rel == "fact_verb" and len(args) == 2 and isinstance(args[1], str):
            return args[1]
    return "*"


def nodes_of(rel, args, ctx, verbs, dom=None):
    """dom: 変数の動詞 → 取りうる動詞の集合（データから求めた範囲。無ければ、すべての動詞）。"""
    v = verb_of(rel, args, ctx)
    if v is None:
        return [(rel, None)]
    if isvar(v) and dom is not None and v in dom:
        return [(rel, x) for x in sorted(dom[v])]
    if v == "*" or isvar(v):
        return [(rel, x) for x in sorted(verbs)] + [(rel, "*")]
    return [(rel, v)]


def collect_verbs(rules):
    vs = set()
    for _, p, h in rules:
        ctx = var_verbs(p)
        for _, rel, args in p:
            v = verb_of(rel, args, ctx)
            if v and not isvar(v) and v != "*":
                vs.add(v)
        for rel, args in h:
            v = verb_of(rel, args, ctx)
            if v and not isvar(v) and v != "*":
                vs.add(v)
    return vs


def edges(rules, verbs, by_verb=True, doms=None):
    """(頭の節点, 前提の節点, 否定か, 法則名) の一覧。doms: 法則名 → {変数の動詞: 動詞の集合}。"""
    out = []
    for name, p, h in rules:
        ctx = var_verbs(p)
        dom = (doms or {}).get(name)
        for rel_h, args_h in h:
            hn = nodes_of(rel_h, args_h, ctx, verbs, dom) if by_verb else [(rel_h, None)]
            for neg, rel_p, args_p in p:
                pn = nodes_of(rel_p, args_p, ctx, verbs, dom) if by_verb else [(rel_p, None)]
                for a in hn:
                    for b in pn:
                        out.append((a, b, bool(neg), name))
    return out


def strata_nodes(es):
    heads = {a for a, _, _, _ in es}
    st = {h: 0 for h in heads}
    for _ in range(len(heads) + 1):
        ch = set()
        for a, b, neg, _ in es:
            if b in st:
                need = st[b] + (1 if neg else 0)
                if need > st[a]:
                    st[a] = need; ch.add(a)
        if not ch:
            return st, None
    return st, sorted(ch, key=str)


def cmd_strata():
    X = SR.setup()
    out = {}
    for S in [("F",), ("R", "F"), ("F", "L"), ("R", "F", "L")]:
        key = "".join(S)
        rules, store = LR.build_form(set(S), X)
        verbs = collect_verbs(rules)
        row = {"rules": len(rules), "verbs": len(verbs)}
        for mode in ("by_relation", "by_verb"):
            es = edges(rules, verbs, by_verb=(mode == "by_verb"))
            st, bad = strata_nodes(es)
            row[mode] = {"nodes": len(st), "edges": len(es), "levels": len(set(st.values())), "cyclic_nodes": None if bad is None else [str(x) for x in bad[:40]], "cyclic_count": 0 if bad is None else len(bad)}
        out[key] = row
        print(key, json.dumps(row, ensure_ascii=False)[:1500], flush=True)
    (RES / "strata.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))


def has_var_verb(p, h):
    ctx = var_verbs(p)
    return any(isvar(verb_of(rel, args, ctx) or "") for _, rel, args in p) or any(isvar(verb_of(rel, args, ctx) or "") for rel, args in h)


def domains_for(rules, laws, F, V):
    """変数の動詞を持つ規則ごとに、変数の動詞が取りうる値を、動詞が決まっている前提だけで F を照合して求める（局所層別。データに依る）。"""
    match_sk, _ = make_match_sk()
    doms = {}
    for (name, p, h), (_, law) in zip(rules, laws):
        if not has_var_verb(p, h):
            continue
        ctx = var_verbs(p)
        vvars = {verb_of(rel, args, ctx) for _, rel, args in p} | {verb_of(rel, args, ctx) for rel, args in h}
        vvars = {v for v in vvars if v and isvar(v)}
        keep = [f for f, (neg, rel, args) in zip(law["assume"], p) if not isvar(verb_of(rel, args, ctx) or "")]
        cs = T.compile_atoms(keep)
        d = {v: set() for v in vvars}
        for b in match_sk(cs, 0, F, V, {}):
            for v in vvars:
                if v in b:
                    d[v].add(b[v])
        doms[name] = d
    return doms


# ---------------------------------------------------------------- 動詞ごとの層の評価
import inspect


def make_match_sk():
    """E10 の `_match_sk`（型検査器の `_match` の前提の項の変数の置き換えを直した版）と、頭の項の置き換え。"""
    src_m = inspect.getsource(T._match)
    a1 = "pat = tuple(b.get(a) if a in V else a for a in args)"
    assert src_m.count(a1) == 1
    new_m = src_m.replace(a1, "pat = tuple(_g(a, b, V) for a in args)").replace("_match(", "_match_sk(")
    ns = dict(T.__dict__)
    ns["_g"] = lambda a, b, V: tuple(ns["_g"](x, b, V) for x in a) if isinstance(a, tuple) else (b.get(a) if a in V else a)
    ns["_gh"] = lambda a, b, V: tuple(ns["_gh"](x, b, V) for x in a) if isinstance(a, tuple) else (b.get(a, a) if a in V else a)
    exec(new_m, ns)
    return ns["_match_sk"], ns["_gh"]


def concrete_node(rel, args):
    """導いた文（変数なし）の節点。F の関係なら文の個体 sk(R, …) の R、または fact_verb の第 2 項。"""
    if rel not in FREL:
        return (rel, None)
    a0 = args[0]
    if isinstance(a0, tuple) and a0 and a0[0] == "sk":
        return (rel, a0[1])
    if rel == "fact_verb":
        return (rel, args[1])
    return (rel, "*")


def evaluate_bv(rules, laws, F, V, st, verbs, doms=None):
    """動詞ごとの層での閉包。規則は、頭の節点の層ごとに適用し、導いた文は、その動詞の節点の層が今の層のものだけを残す。"""
    match_sk, gh = make_match_sk()
    # 規則ごとに、頭の原子の節点の層の集合
    info = []
    for name, p, h in rules:
        ctx = var_verbs(p)
        hl = [sorted({st.get(n, 0) for n in nodes_of(rel, args, ctx, verbs, (doms or {}).get(name))}) for rel, args in h]
        info.append((name, p, h, hl))
    levels = sorted(set(st.values())) or [0]
    steps = {"scan": 0, "add": 0}
    outside = {}
    for level in levels:
        layer = [(name, T.compile_atoms(laws[i][1]["assume"]), [T.atom(f)[1:] for f, ls in zip(laws[i][1]["derive"], hl) if level in ls])
                 for i, (name, p, h, hl) in enumerate(info) if any(level in ls for ls in hl)]
        def heads(outs, b):
            res = []
            for rel, args in outs:
                inst = tuple(gh(a, b, V) for a in args)
                nd = concrete_node(rel, inst)
                if nd not in st:
                    outside[nd] = outside.get(nd, 0) + 1   # 展開の外の動詞の節点で導いた文（数える）
                if st.get(nd, 0) == level or nd not in st:
                    res.append((rel, inst))
            return res
        delta = T.Facts()
        for _, cs, outs in layer:
            for b in list(match_sk(cs, 0, F, V, {})):
                steps["scan"] += 1
                for rel, xs in heads(outs, b):
                    if not F.has(rel, xs):
                        delta.add(rel, xs)
        while delta.by:
            for rel, xss in delta.by.items():
                for xs in xss:
                    F.add(rel, xs); steps["add"] += 1
            new = T.Facts()
            for _, cs, outs in layer:
                for i, (neg, rel, _) in enumerate(cs):
                    if neg or rel == "same" or rel not in delta.by:
                        continue
                    for b in list(match_sk(cs, 0, F, V, {}, (i, delta))):
                        steps["scan"] += 1
                        for r, xs in heads(outs, b):
                            if not F.has(r, xs):
                                new.add(r, xs)
            delta = new
    steps["outside_nodes"] = {str(k): v for k, v in outside.items()}
    return steps


def cmd_eval():
    X = SR.setup()
    forms = [("F",), ("R", "F"), ("F", "L"), ("R", "F", "L")]
    only = sys.argv[2].split(",") if len(sys.argv) > 2 else ["".join(f) for f in forms]
    out = {}
    for S in forms:
        key = "".join(S)
        if key not in only:
            continue
        rules, store = LR.build_form(set(S), X)
        laws = [LR.to_law(*r) for r in rules]
        verbs = collect_verbs(rules)
        es = edges(rules, verbs, by_verb=True)
        st, bad = strata_nodes(es)
        res = {"rules": len(rules), "nodes": len(st), "levels": len(set(st.values())), "cyclic_count": 0 if bad is None else len(bad)}
        two_phase = False
        if bad:
            res["result_static"] = "層の計算が通らない（変数の動詞を、すべての動詞に展開）"
            two_phase = any(has_var_verb(p, h) for _, p, h in rules)
            if not two_phase:
                out[key] = res; print(key, res, flush=True)
                continue
        V = {a for _, p, h in rules for _, rel, args in p for a in (rel, *args) if isinstance(a, str) and a.startswith("?")} | \
            {a for _, p, h in rules for rel, args in h for a in args if isinstance(a, str) and a.startswith("?")} | \
            {x for _, p, h in rules for rel, args in h for a in args if isinstance(a, tuple) for x in a if isinstance(x, str) and x.startswith("?")} | \
            {x for _, p, h in rules for _, rel, args in p for a in args if isinstance(a, tuple) for x in a if isinstance(x, str) and x.startswith("?")}
        W = T.Facts([(r, xs) for r, s in store.by.items() for xs in s])
        t0 = time.time()
        doms = None
        if two_phase:
            idx = [i for i, (_, p, h) in enumerate(rules) if not has_var_verb(p, h)]
            ra, la = [rules[i] for i in idx], [laws[i] for i in idx]
            sta, bada = strata_nodes(edges(ra, verbs, True))
            res["phase_A"] = {"rules": len(ra), "levels": len(set(sta.values())), "cyclic_count": 0 if bada is None else len(bada)}
            if bada:
                res["result"] = "段 A の層の計算が通らない"; out[key] = res; print(key, res, flush=True); continue
            print("phase A start", len(ra), flush=True); tA = time.time()
            stepsA = evaluate_bv(ra, la, W, V, sta, verbs)
            print("phase A done", stepsA, round(time.time() - tA, 1), flush=True)
            res["phase_A"]["steps"] = stepsA
            doms = domains_for(rules, laws, W, V)
            print("domains", {n: {v: len(x) for v, x in d.items()} for n, d in doms.items()}, flush=True)
            res["domains"] = {n: {v: sorted(x) for v, x in d.items()} for n, d in doms.items()}
            st, bad = strata_nodes(edges(rules, verbs, True, doms))
            res["nodes"], res["levels"], res["cyclic_count"] = len(st), len(set(st.values())), 0 if bad is None else len(bad)
            if bad:
                res["result"] = "データから求めた動詞の範囲でも、層の計算が通らない"; res["cyclic_nodes"] = [str(x) for x in bad[:40]]
                out[key] = res; print(key, res, flush=True); continue
        steps = evaluate_bv(rules, laws, W, V, st, verbs, doms)
        res["steps"] = steps; res["seconds"] = round(time.time() - t0, 1)
        got = {h: E.unreify(W, h) for h in X["only46"]}
        res["closure_equal"] = all(got[h] == X["expect"][h] for h in X["only46"])
        res["derived"] = sum(len(v) for v in got.values())
        out[key] = res; print(key, res, flush=True)
        (RES / "e244.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str))
    (RES / "e244.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str))


if __name__ == "__main__":
    {"strata": cmd_strata, "eval": cmd_eval}[sys.argv[1]]()
