#!/usr/bin/env python3
"""事前登録 README の体系 M（混在）。使い方: python3 mixed.py p5|p1。判定はしない。
x.py（体系 X）の close・build・reify_*・make_worlds を使う。"""
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "uniform_x"))
import x as X
import sources as SRC

RES = HERE / "results"; RES.mkdir(exist_ok=True)


def sk(*a):
    return ("sk",) + tuple(a)


# 橋渡しの規則（文 R(x,y) ⇔ 事実の個体）。bridged(?r) で、橋渡しする関係を与える。
BRIDGE_RF = ("bridge_rf", [(False, "?r", ("?x", "?y")), (False, "bridged", ("?r",))],
             [("fact_verb", (sk("?r", "?x", "?y"), "?r")), ("fact_from", (sk("?r", "?x", "?y"), "?x")), ("fact_to", (sk("?r", "?x", "?y"), "?y"))])
BRIDGE_FR = ("bridge_fr", [(False, "fact_verb", ("?f", "?r")), (False, "fact_from", ("?f", "?x")), (False, "fact_to", ("?f", "?y")),
                           (False, "bridged", ("?r",))], [("?r", ("?x", "?y"))])
BRIDGE1_RF = ("bridge1_rf", [(False, "?r", ("?x",)), (False, "bridged1", ("?r",))],
              [("fact_verb", (sk("?r", "?x"), "?r")), ("fact_from", (sk("?r", "?x"), "?x"))])
BRIDGE1_FR = ("bridge1_fr", [(False, "fact_verb", ("?f", "?r")), (False, "fact_from", ("?f", "?x")), (False, "bridged1", ("?r",))],
              [("?r", ("?x",))])
# F の主張（c_S）: 全文（事実の個体）に stated を導く 1 本。
CLAIM = ("claim_stated", [(False, "fact_verb", ("?f", "?r"))], [("stated", ("?f",))])


def rel_arities(src):
    """関係名 → 引数の数。橋渡しの規則は 1 項・2 項の形（3 項以上の関係は、橋渡しの対象に入れない）。"""
    ar = {}
    for r, xs in src["base"]:
        ar[r] = len(xs)
    for _, p, h in src["rules0"]:
        for _, rl, a in p:
            if not rl.startswith("?"): ar.setdefault(rl, len(a))
        for rl, a in h:
            if not rl.startswith("?"): ar.setdefault(rl, len(a))
    return {r: n for r, n in ar.items() if n in (1, 2)}


def build_M(src, with_L, bridged, ar):
    S = {"R", "P"} | ({"L"} if with_L else set())
    P = X.build(src, S)
    rules = list(P.rules) + [BRIDGE_RF, BRIDGE_FR, BRIDGE1_RF, BRIDGE1_FR, CLAIM]
    extra = list(P.extra) + [("bridged" if ar[r] == 2 else "bridged1", (r,)) for r in sorted(bridged)]
    return rules, extra, P


def stated_set(W):
    return {tuple(s[1:]) for (s,) in W.by.get("stated", ())}


def strata_cycle(rules, extra, expand, ar):
    """規則の依存グラフ（関係を節点とする）で、否定の辺を含む循環に入る節点の数。
    関係が変数の位置は、expand（関係の集合）に展開する。"""
    edges = set(); neg = set()
    def rels(rl, args):
        return sorted(r for r in expand if ar[r] == len(args)) if rl.startswith("?") else [rl]
    for _, p, h in rules:
        for rh, ha in h:
            for hh in rels(rh, ha):
                for n, rp, pa in p:
                    for pp in rels(rp, pa):
                        edges.add((pp, hh))
                        if n: neg.add((pp, hh))
    nodes = {a for e in edges for a in e}
    adj = {n: set() for n in nodes}
    for a, b in edges: adj[a].add(b)
    # 強連結成分（反復）
    idx, low, st, on, comp, out = {}, {}, [], set(), {}, []
    sys.setrecursionlimit(10000)
    def sc(v):
        idx[v] = low[v] = len(idx); st.append(v); on.add(v)
        for w in adj[v]:
            if w not in idx: sc(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            c = []
            while True:
                w = st.pop(); on.discard(w); c.append(w)
                if w == v: break
            out.append(c)
    for v in sorted(nodes):
        if v not in idx: sc(v)
    for c in out:
        for v in c: comp[v] = id(c)
    bad = {a for a, b in neg if comp[a] == comp[b]} | {b for a, b in neg if comp[a] == comp[b]}
    return len(bad), sorted(bad)[:6]


def decl_instances(rules, extra):
    """宣言の事実（extra）で変数の関係を展開した規則の依存グラフ。前提に宣言の関係（extra に事実がある関係）の
    正の原子があり、その引数が変数なら、その事実の値ごとに規則を具体化する（体系の型検査器の前処理に当たる）。"""
    decl = {}
    for rl, args in extra:
        decl.setdefault(rl, []).append(args)
    inst = []
    for name, p, h in rules:
        da = [(rl, a) for n, rl, a in p if not n and rl in decl]
        binds = [{}]
        for rl, a in da:
            nb = []
            for b in binds:
                for fact in decl[rl]:
                    if len(fact) != len(a): continue
                    b2 = dict(b); ok = True
                    for v, c in zip(a, fact):
                        if isinstance(v, str) and v.startswith("?"):
                            if b2.setdefault(v, c) != c: ok = False; break
                        elif v != c: ok = False; break
                    if ok: nb.append(b2)
            binds = nb
        for b in binds:
            sub = lambda t: b.get(t, t) if isinstance(t, str) else t
            inst.append((name, [(n, sub(rl), a) for n, rl, a in p], [(sub(rl), a) for rl, a in h]))
    return inst


def strata_cycle_decl(rules, extra, ar):
    return strata_cycle(decl_instances(rules, extra), [], set(), ar)


def main(name):
    src = SRC.SOURCES[name.upper()]()
    worlds = X.make_worlds(src["base"])
    ar = rel_arities(src); ar2 = set(ar)
    # 元の閉包（全関係）と、答え
    X.reset()
    ref_all, ref_ans = [], []
    for w in worlds:
        Wc = X.close(src["rules0"], list(w))
        ref_all.append({r: set(Wc.by.get(r, ())) for r in ar2})
        ref_ans.append(X.answers(Wc, src["ans"], False))
    base_cost = dict(X.COUNT)
    ans2 = {r for r in src["ans"] if r in ar2}
    out = dict(precedent=name, worlds=len(worlds), rules0=len(src["rules0"]), base_cost=base_cost, relations_arity12=len(ar2), answers_arity12=len(ans2), systems={})
    print(name, {k: v for k, v in out.items() if k != "systems"}, flush=True)
    # 比べる相手: 純粋な {R, P}
    P = X.build(src, {"R", "P"})
    X.reset()
    ok = 0
    for k, w in enumerate(worlds):
        Wc = X.close(P.rules, list(w) + list(P.extra))
        ok += X.answers(Wc, src["ans"], False) == ref_ans[k]
    out["pure_RP"] = dict(rules=len(P.rules), same_answers=ok, cost=dict(X.COUNT), cycle_nodes_decl=strata_cycle_decl(P.rules, P.extra, ar)[0])
    print("pure RP", out["pure_RP"], flush=True)
    for with_L in (False, True):
        for rng, bridged in (("all", ar2), ("ans", ans2)):
            key = f"M{'3' if with_L else '1'}_{rng}"
            rules, extra, P = build_M(src, with_L, bridged, ar)
            X.reset(); t1 = time.time()
            same_ans = same_stated = 0; nfv = 0; nst = 0
            for k, w in enumerate(worlds):
                Wc = X.close(rules, list(w) + list(extra))
                same_ans += X.answers(Wc, src["ans"], False) == ref_ans[k]
                want = {sk(r, *xs)[1:] for r in bridged for xs in ref_all[k][r]}
                got = stated_set(Wc)
                same_stated += got == want
                nfv += len(Wc.by.get("fact_verb", ())); nst += len(got)
            cyc_all, ex_all = strata_cycle(rules, extra, ar2, ar)
            cyc_b, ex_b = strata_cycle(rules, extra, bridged, ar)
            cyc_d, ex_d = strata_cycle_decl(rules, extra, ar)
            out["systems"][key] = dict(rules=len(rules), bridged=len(bridged), same_answers=same_ans, same_stated=same_stated, worlds=len(worlds),
                                       fact_verb=nfv, stated=nst, cost=dict(X.COUNT), seconds=round(time.time() - t1, 1),
                                       cycle_nodes_expand_all=cyc_all, cycle_examples_all=ex_all, cycle_nodes_expand_bridged=cyc_b, cycle_examples_bridged=ex_b, cycle_nodes_decl=cyc_d, cycle_examples_decl=ex_d)
            print(key, out["systems"][key], flush=True)
    json.dump(out, open(RES / f"cells_{name}.json", "w"), ensure_ascii=False, indent=1, default=str)


if __name__ == "__main__":
    main(sys.argv[1])
