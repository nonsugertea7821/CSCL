"""実験P 手順4: 代表を選ぶ併合が、規則で書けるかを確かめる。
規則の言語には、名前の順序がない（原子は is・from・to・neg、same、個数の限定のみ）。そこで、順序を入力の文 lt(x,y)（名前が x < y）として与えたとき、
  nonrep(y) :- cc(x,y), lt(x,y).      rep(y) :- node(y), not nonrep(y).
で、各類に代表がちょうど1つ選べるかを調べる。cc は sig_classes から作った組（規則 sc_cc_4 の結果と一致することは、実験Pの本体と ADR 0009 の確認で見ている）。"""
import collections
from common import tc, V, with_aliases

a = lambda rel, p, q=None: {"is": rel, "from": p, **({"to": q} if q else {})}
rules = [
    ("rep_nonrep", {"assume": [a("cc", "var1", "var2"), a("lt", "var1", "var2")], "derive": [a("nonrep", "var2")], "require": []}),
    ("rep_rep", {"assume": [a("node", "var2"), {**a("nonrep", "var2"), "neg": True}], "derive": [a("rep", "var2")], "require": []}),
]
for stage in ("base", "d0", "d1"):
    N, alias = with_aliases(stage)
    cls = tc.sig_classes(N)
    by = collections.defaultdict(list)
    for q, c in cls.items():
        by[c].append(q)
    F = tc.Facts()
    for q in N:
        F.add("node", (q,))
    for g in by.values():
        for p in g:
            for q in g:
                if p != q:
                    F.add("cc", (p, q))
                if p < q:
                    F.add("lt", (p, q))
    tc.evaluate(rules, F, V)
    reps = {x for (x,) in F.by.get("rep", ())}
    per_class = [sum(1 for q in g if q in reps) for g in by.values()]
    print(f"{stage}: ノード {len(N)}、類 {len(by)}、代表 {len(reps)}、代表がちょうど1つでない類 {sum(1 for n in per_class if n != 1)}")
