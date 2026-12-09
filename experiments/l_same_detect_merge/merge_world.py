"""実験L 手順3: 構造の類で併合した世界の world.json を作る。
使い方: python merge_world.py <world_<段>.json> <出力する world_<段>_merged.json>
種・規則の中の要素（定数）を、類の代表（類の中で名前が最小のもの）に置き換え、重複する文を除く。"""
import json
import sys

W = json.load(open(sys.argv[1]))
DEEP = len(sys.argv) > 3 and sys.argv[3] == "--deep"
ix = {e: i for i, e in enumerate(W["elems"])}
rep = {}
for cls in W["classes"]:
    names = sorted(cls)
    r = names[0]
    for n in names:
        if n in ix and r in ix:
            rep[ix[n]] = ix[r]
if DEEP:
    # 式を値に持つ要素（YAML 文字列）の中の名前も、代表に置き換える。置き換えた結果の文字列が同じ要素は1つにする。
    import re
    sub = {n: sorted(c)[0] for c in W["classes"] for n in c if n != sorted(c)[0]}
    pat = re.compile("|".join(re.escape(n) + r"(?![\w])" for n in sorted(sub, key=len, reverse=True))) if sub else None
    elems = list(W["elems"])
    for i, e in enumerate(W["elems"]):
        if pat is None or i in rep:
            continue
        e2 = pat.sub(lambda m: sub[m.group(0)], e)
        if e2 != e:
            if e2 not in ix:
                ix[e2] = len(elems)
                elems.append(e2)
            rep[i] = ix[e2]
    W["elems"] = elems
mp = lambda x: rep.get(x, x)
seen, seed = set(), []
for f in W["seed"]:
    g = (f[0], *[mp(x) for x in f[1:]])
    if g not in seen:
        seen.add(g)
        seed.append(list(g))


def atom(a):
    return {**a, "a": [x if x < 0 else mp(x) for x in a["a"]]}


rules = [{**r, "vn": [mp(x) for x in r["vn"]], "assume": [atom(a) for a in r["assume"]],
          "derive": [atom(a) for a in r["derive"]], "require": [atom(a) for a in r["require"]]} for r in W["rules"]]
M = {**W, "seed": seed, "rules": rules, "py": []}
json.dump(M, open(sys.argv[2], "w"), ensure_ascii=False)
print("deep" if DEEP else "shallow", f"併合された要素 {len(rep) - sum(1 for k, v in rep.items() if k == v)}、種 {len(W['seed'])} → {len(seed)}")
