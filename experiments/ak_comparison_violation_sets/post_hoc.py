"""事後の集計（事前登録にない）。D3 が適用できる（両端の kind が分かる）組に限った3つの集合の内訳と、D1 だけが違反に置く組の軸の対。
使い方: python3 -I post_hoc.py [CMT のルート]（run.py の関数の部分だけを読み込む。V の計算はしない）"""
import collections, itertools, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "run.py"), encoding="utf-8").read().split("def V_head")[0]
exec(compile(src, "run.py", "exec"))
V0 = [("subj.height", "subj.age")]  # S0 の V のうち量の概念の両端の組（run.py の結果: D2+D3 の1組）
out = {}
def analyse(name, axes, ax, conv, V):
    kind_ax = dict(ax); app = [q for q in ax if KIND.get(ax[q])]
    uni = list(itertools.permutations(sorted(app), 2))
    s1, s3 = d1(axes, {q: ax[q] for q in app}), d3(axes, {q: ax[q] for q in app}, kind_ax, conv)
    s2 = {p for p in V if p[0] in app and p[1] in app}
    parts = collections.Counter("+".join(n for n, s in (("D1", s1), ("D2", s2), ("D3", s3)) if p in s) or "なし" for p in uni)
    d1only = collections.Counter((ax[x], ax[y]) for x, y in uni if (x, y) in s1 and (x, y) not in s3)
    d3only = collections.Counter((ax[x], ax[y]) for x, y in uni if (x, y) in s3 and (x, y) not in s1)
    out[name] = dict(applicable_concepts={q: ax[q] for q in sorted(app)}, pairs=len(uni), parts=dict(parts),
                     d1_not_d3_axis_pairs=[f"{a}→{b}:{n}" for (a, b), n in sorted(d1only.items())],
                     d3_not_d1_axis_pairs=[f"{a}→{b}:{n}" for (a, b), n in sorted(d3only.items())])
    print(name, len(app), len(uni), dict(parts), "\nD1だけ", out[name]["d1_not_d3_axis_pairs"], "\nD3だけ", out[name]["d3_not_d1_axis_pairs"], flush=True)
analyse("S0_C0", S0_axes, S0_q, [], [])  # S0 は kind を持つ概念がほぼない（下で S1 の軸から引いた版）
kind_from_S1 = {q: S1_q.get(q, S0_q.get(q)) for q in set(S0_q) | set(S1_q)}
S0k = {q: kind_from_S1[q] for q in S0_q}
analyse("S0_kind_from_S1_C0", S0_axes, S0k, [], V0)
analyse("S1_C0", S1_axes, S1_q, [], [])
analyse("S1_C1", S1_axes, S1_q, CONV["C1"], [])
ax2 = dict(S1_q); ax2.update({"subj.money_usd": "dollar", "subj.money_eur": "euro"}); axes2 = dict(S1_axes)
for a in ("dollar", "euro"): axes2[a] = dict(source="any", value="number", extends="amount")
analyse("S1_usd_eur_C0", axes2, ax2, [], [])
analyse("S1_usd_eur_C1", axes2, ax2, CONV["C1"], [])
json.dump(out, open(os.path.join(HERE, "results", "post_hoc.json"), "w"), ensure_ascii=False, indent=1)
