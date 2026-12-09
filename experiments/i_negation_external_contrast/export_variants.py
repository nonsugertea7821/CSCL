"""実験I 手順2: world.json から、I2 の層の割り当て違い、I6 の P⁺ᵁ、比較対象の世界を作る。
使い方: python export_variants.py <world.json> <出力ディレクトリ>"""
import copy
import json
import random
import sys
from pathlib import Path

W = json.load(open(sys.argv[1]))
OUT = Path(sys.argv[2])
same = W["rels"].index("same")
strong = lambda a: a["n"] == 1 or a["c"] is not None


def split(w):
    rules = []
    for r in w["rules"]:
        if len(r["derive"]) > 1:
            for i, d in enumerate(r["derive"]):
                c = copy.deepcopy(r)
                c["id"], c["derive"] = f"{r['id']}#{i}", [d]
                rules.append(c)
        else:
            rules.append(r)
    return rules


# ---- I2: 強連結成分の位相順序
base = split(W)
heads = {r["derive"][0]["r"] for r in base if r["derive"]}
edges = {h: set() for h in heads}   # h → (p, 強い辺か)
for r in base:
    if r["derive"]:
        h = r["derive"][0]["r"]
        for a in r["assume"]:
            if a["r"] in heads:
                edges[h].add((a["r"], strong(a)))
# Tarjan（再帰なし）
index, low, on, stack, comp, cnt = {}, {}, set(), [], {}, [0]
for root in sorted(heads):
    if root in index:
        continue
    work = [(root, iter(sorted(p for p, _ in edges[root])))]
    index[root] = low[root] = len(index)
    stack.append(root)
    on.add(root)
    while work:
        v, it = work[-1]
        adv = False
        for u in it:
            if u not in index:
                index[u] = low[u] = len(index)
                stack.append(u)
                on.add(u)
                work.append((u, iter(sorted(p for p, _ in edges[u]))))
                adv = True
                break
            elif u in on:
                low[v] = min(low[v], index[u])
        if adv:
            continue
        work.pop()
        if work:
            low[work[-1][0]] = min(low[work[-1][0]], low[v])
        if low[v] == index[v]:
            while True:
                x = stack.pop()
                on.discard(x)
                comp[x] = cnt[0]
                if x == v:
                    break
            cnt[0] += 1
for h in heads:
    for p, s in edges[h]:
        assert not (s and comp[p] == comp[h]), "否定・個数が成分の中を通る"
cdeps = {c: set() for c in range(cnt[0])}
for h in heads:
    for p, _ in edges[h]:
        if comp[p] != comp[h]:
            cdeps[comp[h]].add(comp[p])


def topo(seed):
    rnd, done, order = random.Random(seed), set(), []
    while len(order) < cnt[0]:
        ready = [c for c in cdeps if c not in done and cdeps[c] <= done]
        c = rnd.choice(sorted(ready))
        done.add(c)
        order.append(c)
    return {c: i for i, c in enumerate(order)}


meta = {"成分の数": cnt[0], "導く関係": len(heads), "分けた規則の数": len(base)}
variants = {"min": None, **{f"r{k}": topo(k) for k in range(5)}}
for name, pos in variants.items():
    w = copy.deepcopy(W)
    w["rules"] = copy.deepcopy(base)
    if pos is not None:
        for r in w["rules"]:
            if r["derive"]:
                r["level"] = pos[comp[r["derive"][0]["r"]]]
    json.dump(w, open(OUT / f"world_var_{name}.json", "w"), ensure_ascii=False)

# ---- I6: P⁺ᵁ（否定が ¬same だけの規則を含める）
w = copy.deepcopy(W)
excl = []
for r in w["rules"]:
    if r["derive"] and any((a["n"] == 1 and a["r"] != same) or a["c"] is not None for a in r["assume"]):
        excl.append(r["id"])
        r["derive"] = []
w["excluded"] = excl
json.dump(w, open(OUT / "world_posU.json", "w"), ensure_ascii=False)

# ---- 比較対象
w = copy.deepcopy(W)
a = W["rels"].index("after")
w["seed"] += [[a, 0, 1], [a, 1, 0]]
json.dump(w, open(OUT / "world_ctrl.json", "w"), ensure_ascii=False)
json.dump({**meta, "P⁺ᵁ から除いた規則": len(excl)}, open(OUT / "variants_meta.json", "w"), ensure_ascii=False)
print(meta, "P⁺ᵁ から除いた規則", len(excl))
