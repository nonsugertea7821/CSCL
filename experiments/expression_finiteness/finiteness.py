"""関係ごとに、Expression（折り畳まれた定義を全部展開し、表示語を除き、基礎の関係だけで書いたもの）の展開が、有限で終わるかを数える。
使い方: python3 finiteness.py <ライブラリのルート（#269 のブランチ）> <出力 JSON>
world.py は #277（exp/mixed-forms-axes）の写し。型検査器をメモリ上で書き換えて使う（リポジトリのファイルは変えない）。"""
import sys, os, json, collections, glob, yaml
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from world import *
ROOT, OUT = sys.argv[1], sys.argv[2]
T, _, _ = load_checker(ROOT)
TT, O, Dm = T.build(); V = T.variables(O) | {"rel_r"}
W = World(T, T.law_rules(O), list(TT.syntax_facts()), V)
ex = W.expanded()
lv = W.levels()

# 依存グラフ: 展開後の法則ごとに、結論の関係 h から、前提の関係 p へ辺 h→p（前提が否定なら負の辺）
edges = collections.defaultdict(set); neg = set(); laws_of = collections.defaultdict(list)
for name, l in ex:
    prem = [T.atom(p) for p in l["assume"]]
    for h in l["derive"]:
        hr = T.atom(h)[1]; laws_of[hr].append([(r, n or False) for n, r, _a in prem])
        for n, r, _a in prem:
            edges[hr].add(r)
            if n or T.counted(next(p for p in l["assume"] if T.atom(p)[1] == r)): neg.add((hr, r))
heads = set(laws_of)
rels = set(heads) | {r for s in edges.values() for r in s} | {r for r, _ in W.facts}
rels -= V | {"same"} if False else set()
rels = {r for r in rels if r not in V}

# 強連結成分（Tarjan）
idx = {}; low = {}; st = []; on = set(); comps = []; c = [0]
def sc(v):
    idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
    for w in edges.get(v, ()):
        if w in V: continue
        if w not in idx: sc(w); low[v] = min(low[v], low[w])
        elif w in on: low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = st.pop(); on.discard(w); comp.append(w)
            if w == v: break
        comps.append(comp)
sys.setrecursionlimit(10000)
for r in sorted(rels): 
    if r not in idx: sc(r)
recursive = {r for comp in comps for r in comp if len(comp) > 1 or r in edges.get(r, ())}
# 再帰する関係に到達できる関係
reach = {}
def reaches(r, seen=()):
    if r in reach: return reach[r]
    if r in recursive: reach[r] = True; return True
    out = any(reaches(x, seen + (r,)) for x in edges.get(r, ()) if x not in seen and x not in V)
    reach[r] = out; return out
for r in rels: reaches(r)

# 再帰に到達しない導かれる関係の、展開の段数と、基礎の関係だけの選択肢（法則ごとの選択肢の和、前提ごとの選択肢の積）の数
CAP = 10 ** 6; depth = {}; alts = {}
def unfold(r):
    if r in depth: return
    if r not in heads: depth[r] = 0; alts[r] = 1; return
    d = 0; a = 0
    for body in laws_of[r]:
        prod = 1
        for p, _n in body:
            if p in V: continue
            unfold(p); d = max(d, depth[p] + 1); prod = min(CAP, prod * alts[p])
        a = min(CAP, a + prod)
    depth[r] = d; alts[r] = a
for r in rels:
    if r not in recursive and not reach[r]: unfold(r)

# 種類
lib = {}
for p in sorted(glob.glob(ROOT + "/cscl/library/*/*.yaml")):
    d = yaml.safe_load(open(p, encoding="utf-8")); lib[d["domain"]] = d
kind = {}; nodes = set(); declared_base = set()
for dom, d in lib.items():
    for k, v in (d.get("individuals") or {}).items():
        if isinstance(v, dict): kind[k] = v.get("is")
    nodes |= set((d.get("nodes") or {}).keys())
    declared_base |= set((d.get("base") or {}).keys())
def klass(r):
    if r not in heads: return "導く法則が無い"
    if r in recursive: return "再帰（自分に到達する）"
    if reach[r]: return "再帰する関係を読む"
    return "静的と決定できる（再帰に到達しない）"
def where(r): return "個体 law_relation" if kind.get(r) == "law_relation" else "ノード" if r in nodes else "どちらでもない"
tab = collections.defaultdict(list)
for r in sorted(rels): tab[(klass(r), where(r))].append(r)
neg_in = {r for r in rels if any((r, x) in neg for x in edges.get(r, ()))}
res = {
 "関係の数": len(rels), "展開後の法則": len(ex), "宣言された基礎の関係（base 節）": sorted(declared_base),
 "分類": {f"{a} / {b}": {"n": len(v), "examples": v[:10]} for (a, b), v in sorted(tab.items())},
 "再帰する強連結成分": [sorted(cp) for cp in comps if len(cp) > 1 or cp[0] in edges.get(cp[0], ())],
 "静的と決定できる関係の展開": {"最大の段数": max([depth[r] for r in depth if r in heads] or [0]), "最大の選択肢の数": max([alts[r] for r in depth if r in heads] or [0]),
     "段数ごとの関係の数": dict(sorted(collections.Counter(depth[r] for r in depth if r in heads).items()))},
 "層（W.levels）ごとの関係の数": dict(sorted(collections.Counter(lv[r] for r in rels).items())),
 "否定の前提を持つ導かれる関係の数": len(neg_in),
 "確認: r_ancestor は再帰": "r_ancestor" in recursive,
}
# 層 × 分類
cross = collections.defaultdict(int)
for r in rels: cross[f"層{lv[r]} / {klass(r)}"] += 1
res["層 × 分類"] = dict(sorted(cross.items()))
json.dump(res, open(OUT, "w"), ensure_ascii=False, indent=1); print(json.dumps(res, ensure_ascii=False, indent=1))
