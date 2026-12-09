"""実験M 手順1: N の形を測る。使い方: python shape.py <作業ディレクトリ> <出力する md>"""
import collections, json, sys
from pathlib import Path
D = Path(sys.argv[1]); DROP = ("display", "gloss"); md = ["# 実験M 手順1: N の形（自動生成）\n"]
for st in ("base", "d0", "d1"):
    J = json.load(open(D / f"nodes_{st}.json")); N, cls = J["N"], J["cls"]
    kinds, depth, dupl, refs_nodes, keys = collections.Counter(), [0], [0], set(), collections.Counter()
    def walk(x, q, d):
        depth[0] = max(depth[0], d)
        if isinstance(x, str):
            kinds["参照" if x in N else "文字列"] += 1
            if x in N: refs_nodes.add(q)
        elif isinstance(x, dict):
            kinds["辞書"] += 1
            for k, v in x.items():
                keys[k] += 1; walk(v, q, d + 1)
        elif isinstance(x, list):
            kinds["リスト"] += 1
            c = collections.Counter(json.dumps(v, sort_keys=True, ensure_ascii=False) for v in x)
            dupl[0] += sum(1 for v in c.values() if v > 1)
            for v in x: walk(v, q, d + 1)
        else:
            kinds[type(x).__name__] += 1
    for q, n in N.items():
        for k, v in n.items():
            if k not in DROP:
                keys[k] += 0; walk(v, q, 1)
    # 分割の細分の回数
    rounds, c, n_ = 0, {q: 0 for q in N}, 1
    def canon(x, c):
        if isinstance(x, str): return f"<{c[x]}>" if x in N else json.dumps(x, ensure_ascii=False)
        if isinstance(x, dict): return "{" + ",".join(f"{json.dumps(k)}:{canon(v,c)}" for k, v in sorted(x.items())) + "}"
        if isinstance(x, list): return "[" + ",".join(sorted(canon(v, c) for v in x)) + "]"
        return json.dumps(x, default=str)
    while True:
        rounds += 1
        keys_ = {q: (c[q], canon({k: v for k, v in N[q].items() if k not in DROP}, c)) for q in N}
        ids = {k: i for i, k in enumerate(sorted(set(keys_.values())))}
        c = {q: ids[keys_[q]] for q in N}
        if len(ids) == n_: break
        n_ = len(ids)
    md += [f"## 段 {st}", f"- ノード {len(N)}、類 {len(set(cls.values()))}、分割の細分の回数 {rounds}（最後の1回は、類が増えないことの確認）。",
           f"- 式の部分の形: {dict(kinds)}。入れ子の最大の深さ {depth[0]}。",
           f"- 同じ正規形の要素を2つ以上含むリストの数: {dupl[0]}。",
           f"- 他のノードへの参照を含む式を持つノード: {len(refs_nodes)}。",
           f"- 鍵（上位12）: {dict(collections.Counter({k: v for k, v in keys.items() if v}).most_common(12))}", ""]
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md)); print("\n".join(md))
