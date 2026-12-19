#!/usr/bin/env python3
"""記憶ドメインの読み出し。
  recall.py keys           キーの一覧（種類ごと。識別子と表示語）
  recall.py KEY            記録の本文と、参照の連鎖（推移的閉包）の本文
  recall.py measure        キーの一覧の字数と、各記録を引いたときの読込量
"""
import sys
from pathlib import Path
import yaml

P = Path(__file__).resolve().parents[2] / "cscl/library/memory/memory.yaml"
D = yaml.safe_load(open(P, encoding="utf-8"))
I = {k: v for k, v in D["individuals"].items() if k != "memory" and str(v.get("is","")).startswith("m_")}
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
    r = I[k]
    return f"[{r['is']}] {k}（{r['display']}）: {r['val']['text']}"


def keys():
    out = []
    for kind in sorted({r["is"] for r in I.values()}):
        for k, r in I.items():
            if r["is"] == kind:
                out.append(f"{kind}\t{k}\t{r['display']}")
    return out


if __name__ == "__main__":
    a = sys.argv[1]
    if a == "keys":
        print("\n".join(keys()))
    elif a == "measure":
        kl = "\n".join(keys())
        full = sum(len(line(k)) for k in I)
        print(f"記録 {len(I)} 件、本文の合計 {full} 字、キーの一覧 {len(kl)} 字")
        sizes = {k: sum(len(line(x)) for x in closure(k)) for k in I}
        print("各記録を引いたときの読込量（その記録と、参照の連鎖の本文。字）:")
        for k, v in sorted(sizes.items(), key=lambda t: -t[1]):
            print(f"  {k}: {v}（連鎖の長さ {len(closure(k))}）")
        print(f"最大 {max(sizes.values())} 字 / 平均 {sum(sizes.values())/len(sizes):.0f} 字")
    else:
        for k in closure(a):
            print(line(k))
