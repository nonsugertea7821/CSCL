"""base の「他の違反」の中身を数える（実験P の結果の読みのため）。"""
import collections
from common import tc, V, STRUCT_RULES, with_aliases, base_facts
N, _ = with_aliases("base")
bf = base_facts(N)
print("文（重複を含む）", len(bf), "重複を除く", len(set(bf)))
F = tc.Facts(tc.structure_facts(N))
for r, xs in bf: F.add(r, xs)
viol = tc.evaluate(STRUCT_RULES, F, V)
print("構造の規則のみで評価した違反", len(viol), collections.Counter(v[0] for v in viol).most_common(5))
print(viol[:2])
