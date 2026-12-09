"""実験I I4（手順の変更後）: 否定・個数の前提を除いた規則で閉じた世界 Π（可能な原子）の上で、規則の例（ground の規則）を作り、
正の依存（導く原子 → 正の前提の原子）に循環があるかを調べる。種の原子は、無条件に成り立つので、依存の出発点にしない。
使い方: python i4_tight.py <出力する md>"""
import collections
import copy
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = sys.argv[1]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402

T, O, Dm = tc.build()
V = tc.variables(O)
rules = tc.law_rules(O)
seed_items = T.syntax_facts()
seedset = {(r, xs) for r, xss in tc.Facts(seed_items).by.items() for xs in xss}
mod = []
for lid, l in rules:
    if l["derive"]:
        l2 = copy.deepcopy(l)
        l2["assume"] = [f for f in l["assume"] if not tc.atom(f)[0] and tc.counted(f) is None]
        mod.append((lid, l2))
FP = tc.Facts(seed_items)
tc.evaluate(mod, FP, V)
n_pi = sum(len(x) for x in FP.by.values())
FM = tc.Facts(seed_items)
tc.evaluate(rules, FM, V)   # M（否定・個数も使った世界）
edges, ninst, capped = collections.defaultdict(set), 0, []
t0 = time.time()
for lid, l in mod:
    cnt = 0
    for b in tc.matches(l["assume"], FP, V):
        cnt += 1
        body = []
        for f in l["assume"]:
            _, r, args = tc.atom(f)
            if r != "same":
                body.append((r, tuple(b.get(a, a) if a in V else a for a in args)))
        for d in l["derive"]:
            _, r, args = tc.atom(d)
            h = (r, tuple(b.get(a, a) if a in V else a for a in args))
            if h in seedset:
                continue
            for x in body:
                if x != h or True:
                    edges[h].add(x)
        if cnt >= 3_000_000:
            capped.append(lid)
            break
    ninst += cnt


def sccs(edges):
    idx, low, on, st, out, c = {}, {}, set(), [], [], [0]
    for root in list(edges):
        if root in idx:
            continue
        work = [(root, iter(list(edges.get(root, ()))))]
        idx[root] = low[root] = c[0]
        c[0] += 1
        st.append(root)
        on.add(root)
        while work:
            v, it = work[-1]
            adv = False
            for u in it:
                if u not in idx:
                    idx[u] = low[u] = c[0]
                    c[0] += 1
                    st.append(u)
                    on.add(u)
                    work.append((u, iter(list(edges.get(u, ())))))
                    adv = True
                    break
                elif u in on:
                    low[v] = min(low[v], idx[u])
            if adv:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    x = st.pop()
                    on.discard(x)
                    comp.append(x)
                    if x == v:
                        break
                out.append(comp)
    return out


cyc = [c for c in sccs(edges) if len(c) > 1 or c[0] in edges.get(c[0], ())]
rel_cnt = collections.Counter(a[0] for c in cyc for a in c)
in_m = [a for c in cyc for a in c if a[1] in FM.by.get(a[0], ())]
in_m_rel = collections.Counter(a[0] for a in in_m)
md = ["# 実験I I4 結果（手順の変更後。自動生成）\n",
      f"否定・個数の前提を除いた規則で閉じた世界 Π: {n_pi} 文（M は 67,424 文）。Π の上の規則の例（ground の規則）: {ninst} 件。上限に達した規則: {capped or 'なし'}。",
      f"依存の辺を持つ原子（種でない導く原子）: {len(edges)}。実行時間 {time.time() - t0:.0f} 秒。",
      f"正の依存の循環（大きさ2以上、または自己ループ）をなす強連結成分: {len(cyc)} 個、そこに入る原子: {sum(len(c) for c in cyc)}。",
      f"tight（循環なし）: {'はい' if not cyc else 'いいえ'}"]
if cyc:
    md.append(f"循環に入る原子のうち M の文: {len(in_m)}（関係: {dict(in_m_rel)}）。残りは Π にあって M に無い原子。")
    md.append("循環に入る原子の関係（Π）: " + ", ".join(f"{k}: {v}" for k, v in rel_cnt.most_common(12)))
    big = max(cyc, key=len)
    md.append(f"最大の成分: {len(big)} 原子（例: {sorted(big, key=str)[:3]}）")
open(OUT, "w", encoding="utf-8").write("\n".join(md) + "\n")
print("\n".join(md))
