"""実験P 手順1: syntax_facts が出す2項の関係の一覧と、文の数を、世界ごとに出す。"""
import collections
from common import with_aliases, base_facts

for stage in ("base", "d0", "d1"):
    N, alias = with_aliases(stage)
    try:
        bf = base_facts(N)
    except Exception as e:  # 別名のノードで syntax_facts が失敗する場合は、そのまま記録する
        print(stage, "失敗", type(e).__name__, e); continue
    c = collections.Counter(r for r, _ in bf)
    print(f"{stage}: ノード {len(N)}、別名 {len(alias)}、2項の関係 {len(c)} 個、文 {len(bf)}")
    for r, n in sorted(c.items()):
        print(f"  {r}: {n}")
