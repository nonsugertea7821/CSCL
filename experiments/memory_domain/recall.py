#!/usr/bin/env python3
"""記憶ドメインの読み出し。
  recall.py keys           キーの一覧（種類ごと。識別子）
  recall.py KEY            記録と、参照の連鎖（推移的閉包）の各記録の、種類と参照先
  recall.py measure        キーの一覧の記録数と、各記録を引いたときの読込量（記録の数）
"""
import sys
from pathlib import Path
import yaml

P = Path(__file__).resolve().parents[2] / "cscl/library/memory/memory.yaml"
D = yaml.safe_load(open(P, encoding="utf-8"))
I = {k: v for k, v in D["individuals"].items() if k != "memory" and str(v.get("is","")).startswith("m_")}
NODES = set(D.get("nodes", {}))
REFS = {}
for f in D["facts"]:
    if f["is"] == "v_refer":
        REFS.setdefault(f["from"], []).append(f["to"])


def closure(k):
    seen, st = [], [k]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.append(x)
        st.extend(REFS.get(x, []))
    return seen


def line(k):
    if k not in I:  # 参照先が、記録でなく概念（ノード・領域の個体）のとき
        kind = "ノード" if k in NODES else "領域の個体"
        return f"({kind}) {k}"
    r = I[k]
    return f"[{r['is']}] {k} → {', '.join(map(str, REFS.get(k, [])))}"


def keys():
    out = []
    for kind in sorted({r["is"] for r in I.values()}):
        for k, r in I.items():
            if r["is"] == kind:
                out.append(f"{kind}\t{k}")
    return out


if __name__ == "__main__":
    a = sys.argv[1]
    if a == "keys":
        print("\n".join(keys()))
    elif a == "measure":
        print(f"記録 {len(I)} 件、キーの一覧 {len(keys())} 行")
        sizes = {k: len(closure(k)) for k in I}
        print("各記録を引いたときの読込量（参照の連鎖の記録の数）:")
        for k, v in sorted(sizes.items(), key=lambda t: -t[1]):
            print(f"  {k}: {v}")
        print(f"最大 {max(sizes.values())} 件 / 平均 {sum(sizes.values())/len(sizes):.1f} 件")
    else:
        for k in closure(a):
            print(line(k))
