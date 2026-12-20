#!/usr/bin/env python3
"""記憶の索引性の検査（experiments/memory_index の案 A+B）。
I3: 入口（畳まれていない記録）から、v_fold・v_refer の連鎖で、全記録に届く。
I2: 入口の数が、種類の数 × 畳み込みの幅 以下（記録が増えても一定の上限）。
I1: about は、読んだ記録の数 = 答えの小さい側の記録の数（答えの数に比例）。"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import recall as R
B_WIDTH = 8  # build_memory.py の B と同じ（畳み込みの幅）

ents, cons = R.top()
reach = set()
for e in ents:
    reach |= set(R.closure(e))
miss = [k for k in R.I if k not in reach]
kinds = len({r["is"] for r in R.I.values()})
bad = []
if miss:
    bad.append(f"I3: 入口から届かない記録 {len(miss)} 件: {miss[:5]}")
if len(ents) > kinds * B_WIDTH:
    bad.append(f"I2: 入口 {len(ents)} 件が上限 {kinds * B_WIDTH} を超える")
ans, read = R.about("memory")
if read != len([k for k in R.I if "memory" in R.REFS.get(k, [])]) or len(ans) > read:
    bad.append("I1: about の読んだ記録の数が、概念を参照する記録の数と合わない")
print(f"記録 {len(R.I)}、入口 {len(ents)}（上限 {kinds * B_WIDTH}）、概念 {len(cons)}、届かない {len(miss)}")
print("合格" if not bad else "不合格: " + "; ".join(bad))
sys.exit(1 if bad else 0)
