"""追加 1（対照）: 違反のある世界で、表示語の文を除いたときの違反の差。使い方: python -I experiments/display_removal_laws/erase_display_control.py（リポジトリの根から）。
(a) 同じ領域の 2 ノードに同じ表示語を足す（法則 unique_in_domain が読む）。(b) 表示語と無関係な違反を足す（extends の循環）。"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import erase_display as E   # 本体を実行して読み込む（出力は一度出る）
T = E.T; facts = E.facts

nodes = [f[1][0] for f in facts if f[0] == "display"]
dom = {f[1][0]: f[1][1] for f in facts if f[0] == "domain"}
ext = [f[1] for f in facts if f[0] == "extends"]
# (a) 同じ領域の 2 ノード
import collections
by = collections.defaultdict(list)
for n in nodes:
    if dom.get(n): by[dom[n]].append(n)
group = next(v for v in by.values() if len(v) >= 2)   # 最初の実行で、先頭のノードと同じ領域のノードが見つからず StopIteration。2 ノード以上ある領域を選ぶ
first, second = group[0], group[1]
word = next(f[1][1] for f in facts if f[0] == "display" and f[1][0] == first)
wa = facts + [("display", (second, word))]
# (b) extends の循環
a, b = ext[0]
wb = facts + [("extends", (b, a))]
out = {"a_pair": [first, second, word], "b_cycle": [a, b]}
for name, w in (("a", wa), ("b", wb), ("a+b", wa + [("extends", (b, a))])):
    A = E.compare(name, w, [f for f in w if f[0] != "display"])
    out[name] = A
print(json.dumps(out, ensure_ascii=False, indent=1))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "erase_display_control.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
