"""追加 3。使い方: python3 bridge_finiteness.py <ライブラリのルート> <出力 JSON>"""
import sys, json, collections, statistics
ROOT, OUT = sys.argv[1], sys.argv[2]
sys.argv = ["finiteness.py", ROOT, "/dev/null"]
FP = __file__.replace("bridge_finiteness.py", "finiteness.py")
src = open(FP, encoding="utf-8").read().replace("json.dump(res, open(OUT", "#").replace("print(json.dumps(res, ensure_ascii=False, indent=1))", "")
g = {"__file__": FP}; exec(compile(src, "finiteness.py", "exec"), g)
T, W, V, ex, rels, lv, heads = g["T"], g["W"], g["V"], g["ex"], g["rels"], g["lv"], g["heads"]
bridging_rules = g["bridging_rules"]

def edges_of(laws):
    e = collections.defaultdict(set)
    for _, l in laws:
        for h in l["derive"]:
            hr = T.atom(h)[1]
            for p in l["assume"]: e[hr].add(T.atom(p)[1])
    return e
def cyc_and_free(e, nodes):
    """閉路に入る関係の集合と、閉路に着かない関係（N4 を満たす）の集合。"""
    nodes = {n for n in nodes if n not in V}
    idx, low, st, on, comps, c = {}, {}, [], set(), [], [0]
    def sc(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in e.get(v, ()):
            if w in V: continue
            if w not in idx: sc(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            comps.append(comp)
    allv = set(nodes) | {w for s in e.values() for w in s if w not in V} | set(e)
    allv = {n for n in allv if n not in V}
    for v in sorted(allv):
        if v not in idx: sc(v)
    rec = {r for cp in comps for r in cp if len(cp) > 1 or r in e.get(r, ())}
    memo = {}
    def reaches(r, seen=()):
        if r in memo: return memo[r]
        if r in rec: memo[r] = True; return True
        o = any(reaches(x, seen + (r,)) for x in e.get(x if False else r, ()) if x not in seen and x not in V)
        memo[r] = o; return o
    for r in allv: reaches(r)
    return rec, {r for r in nodes if not memo[r]}

sys.setrecursionlimit(10000)
res = {}
# 問い 1: 閉路を作る辺の出どころ
decl = [(n, l) for n, l in ex if n.startswith("rel_include[") or n.startswith("rel_compose[")]
plain = [(n, l) for n, l in ex if not (n.startswith("rel_include[") or n.startswith("rel_compose["))]
e_all = edges_of(ex); e_plain = edges_of(plain); e_decl = edges_of(decl)
rec_all, free_all = cyc_and_free(e_all, rels)
rec_plain, free_plain = cyc_and_free(e_plain, rels)
res["問い1"] = {"展開後の法則": len(ex), "宣言から展開した法則": len(decl), "直接書かれた法則": len(plain),
    "再帰する関係（すべて）": len(rec_all), "再帰する関係（直接書かれた法則だけ）": len(rec_plain),
    "宣言を足すと再帰に入る関係": sorted(rec_all - rec_plain), "N4 を満たす関係（すべて）": len(free_all), "N4 を満たす関係（直接書かれた法則だけ）": len(free_plain)}
# 問い 2: 橋渡しの範囲 B
ar = W.arities(); cand = sorted(r for r in rels if ar.get(r) and ar[r] & {1, 2, 3} and r not in {"incl", "comp_l", "comp_m", "comp_t"})
BF = ["bf0_verb", "bf0_from", "bf0_to", "bf0_mid", "bf0_stated"]
def with_bridge(B):
    e = collections.defaultdict(set, {k: set(v) for k, v in e_all.items()})
    for r in B:
        for b in BF[:3]:
            e[r].add(b); e[b].add(r)
    return e
def n4(B):
    e = with_bridge(B); rec, free = cyc_and_free(e, rels)
    return len(free & free_all), len(rec & set(rels))
base_free = len(free_all)
single = {r: base_free - n4({r})[0] for r in cand}
vals = sorted(single.values())
layers = {L: [r for r in cand if lv[r] == L] for L in sorted({lv[r] for r in cand})}
res["問い2"] = {"対象の関係の数": len(cand), "N4 を満たす関係（橋渡し前）": base_free,
    "B が 1 関係: 減る数の最小": vals[0], "中央値": statistics.median(vals), "最大": vals[-1],
    "B が 1 関係: 減る数が 0 の関係の数": sum(1 for v in vals if v == 0),
    "層ごとの B": {str(L): {"関係数": len(rs), "N4 を満たす数": n4(set(rs))[0], "減る数": base_free - n4(set(rs))[0]} for L, rs in layers.items()},
    "全関係の B": {"N4 を満たす数": n4(set(cand))[0], "減る数": base_free - n4(set(cand))[0]},
    "案3（前処理。辺を足さない）": {"N4 を満たす数": base_free, "減る数": 0}}
# 検算: 層 0 の全関係を、橋渡しの規則で展開
B0 = [r for r in cand if lv[r] == 0]
rules = bridging_rules(0, {max(ar[r]) for r in B0}); facts = [(f"bridged{max(ar[r])}_0", (r,)) for r in B0]
F = T.Facts(list(W.facts) + facts); ex2, errs = T.expand_relation_vars(list(W.rules) + rules, F, W.W)
rec2, free2 = cyc_and_free(edges_of(ex2), rels)
res["検算"] = {"層 0 の関係数": len(B0), "展開後の法則": len(ex2), "辺を足す計算: N4 を満たす数": n4(set(B0))[0], "展開した依存グラフ: N4 を満たす数": len(free2 & free_all), "一致": n4(set(B0))[0] == len(free2 & free_all)}
json.dump(res, open(OUT, "w"), ensure_ascii=False, indent=1); print(json.dumps(res, ensure_ascii=False, indent=1))
