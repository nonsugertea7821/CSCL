"""（追加 1）ノードの式（display・gloss を除く）が参照するノードの有向グラフに、閉路があるかを数える。
結果を見て足した。理由: 関係の側（finiteness.py）では、構造の類を導く法則（structure 領域）の関係 143 個が対象外だった。
ノードの式は、型検査器の sig_classes（表示語と注釈を落とした式を最後まで展開して類に分ける）が既に扱っているので、
展開が有限かを、ノードの参照の閉路で確かめる。
使い方: python3 node_refs.py <ライブラリのルート> <出力 JSON>"""
import sys, os, json, collections
ROOT, OUT = sys.argv[1], sys.argv[2]
sys.path.insert(0, ROOT + "/cscl/bootstrap/type_checker")
import type_checker as T
TT, O, Dm = T.build(); N = O["nodes"] if "nodes" in O else None
if N is None: raise SystemExit("O に nodes が無い: " + ",".join(O.keys()))
drop = ("display", "gloss")
def refs(x, out):
    if isinstance(x, str):
        if x in N: out.add(x)
    elif isinstance(x, dict):
        for v in x.values(): refs(v, out)
    elif isinstance(x, list):
        for v in x: refs(v, out)
def graph(keys_filter):
    g = {}
    for n, v in N.items():
        out = set(); refs({k: w for k, w in v.items() if k not in drop and keys_filter(k)}, out); g[n] = out
    return g
def cycles(g):
    idx, low, st, on, comps, c = {}, {}, [], set(), [], [0]
    sys.setrecursionlimit(10000)
    def sc(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in g[v]:
            if w not in idx: sc(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            comps.append(comp)
    for v in g:
        if v not in idx: sc(v)
    return [sorted(cp) for cp in comps if len(cp) > 1 or cp[0] in g[cp[0]]]
res = {"ノードの数": len(N)}
for name, flt in (("全ての鍵（extends を含む）", lambda k: True), ("extends だけ", lambda k: k == "extends"), ("extends 以外", lambda k: k != "extends")):
    g = graph(flt); cy = cycles(g)
    res[name] = {"辺の数": sum(len(s) for s in g.values()), "参照を持つノードの数": sum(1 for s in g.values() if s), "閉路に入るノードの数": sum(len(c) for c in cy), "閉路の数": len(cy), "閉路の例": cy[:5]}
# 鍵ごとの参照
byk = collections.Counter()
for n, v in N.items():
    for k, w in v.items():
        if k in drop: continue
        o = set(); refs(w, o)
        if o: byk[k] += 1
res["参照を含む鍵ごとのノード数"] = dict(byk.most_common())
json.dump(res, open(OUT, "w"), ensure_ascii=False, indent=1); print(json.dumps(res, ensure_ascii=False, indent=1))
