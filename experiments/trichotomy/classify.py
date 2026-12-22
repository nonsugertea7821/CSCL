"""目的・規範・記憶の 3 分類（ADR 0017 の全域性）を、ライブラリの要素（ノード・個体）に当てて数える。

調べたこと: cscl/library/ の各領域（ディレクトリ）を、根の 3 つの語から導いた柱（目的・規範・記憶）の
どれか 1 つに割り当て、ノードと個体のすべてが、ちょうど 1 つの柱に入るかを数える。
割り当ての根拠（ADR 0017）:
  目的 = 概念を一意に「記述し・解釈し・実行する」基準を定める領域（記述・解釈・実行の 3 動詞）
  規範 = 理解に必要な範囲が規模の 2 乗で増えない制約と、窓の有限性（観測の段数 K）を定める領域
  記憶 = 窓の外に記録を持つ領域
使い方: python3 experiments/trichotomy/classify.py [--json]
"""
import json, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2] / "cscl" / "library"
PILLAR = {
    # 記述
    "syntax": "目的", "ontology": "目的", "std": "目的", "ja_basic": "目的", "en_basic": "目的",
    "ja_dict": "目的", "signature": "目的", "structure": "目的",
    # 解釈
    "interp": "目的",
    # 実行
    "runtime": "目的", "exec": "目的", "exec_world": "目的",
    # 規範
    "norm": "規範", "obsk": "規範",
    # 記憶
    "memory": "記憶",
}

def count(root=ROOT):
    rows, unmapped = [], []
    for f in sorted(Path(root).glob("*/*.yaml")):
        d = yaml.safe_load(f.read_text(encoding="utf-8")) or {}
        name = f.parent.name
        n, i = len(d.get("nodes") or {}), len(d.get("individuals") or {})
        if name not in PILLAR:
            unmapped.append(name)
        rows.append((name, PILLAR.get(name), n, i))
    return rows, unmapped

if __name__ == "__main__":
    rows, unmapped = count()
    tot = {}
    for name, p, n, i in rows:
        t = tot.setdefault(p, [0, 0, 0]); t[0] += 1; t[1] += n; t[2] += i
    if "--json" in sys.argv:
        print(json.dumps({"rows": rows, "unmapped": unmapped, "total": tot}, ensure_ascii=False)); sys.exit(0)
    print("| 領域 | 柱 | ノード | 個体 |\n|---|---|---|---|")
    for name, p, n, i in rows: print(f"| {name} | {p} | {n} | {i} |")
    print("\n| 柱 | 領域 | ノード | 個体 |\n|---|---|---|---|")
    for p in ("目的", "規範", "記憶", None):
        if p in tot: print(f"| {p} | {tot[p][0]} | {tot[p][1]} | {tot[p][2]} |")
    print(f"\nノード合計 {sum(t[1] for t in tot.values())}、個体合計 {sum(t[2] for t in tot.values())}、どの柱にも入らない領域 {unmapped}")
    sys.exit(1 if unmapped else 0)
