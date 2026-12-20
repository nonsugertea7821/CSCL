#!/usr/bin/env python3
"""記憶ドメインの読み出し。
  recall.py keys           キーの一覧（種類ごと。識別子）
  recall.py KEY            記録と、参照の連鎖（推移的閉包）の各記録の、種類と参照先
  recall.py about C [C2]   概念 C（と C2）を参照する記録（逆引き。2 概念は積）。読んだ記録の数と答えの数も出す
  recall.py top            カノンに載る入口（最上位の畳み込み・畳まれない記録）と概念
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
    if f["is"] in ("v_refer", "v_fold"):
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


FOLDED = {c for f in D["facts"] if f["is"] == "v_fold" for c in [f["to"]]}


def top():
    """入口: どの畳み込みにも畳まれていない記録（最上位の畳み込みと、畳まれない記録）と、記録が参照する概念。"""
    ents = [k for k in I if k not in FOLDED]
    cs = sorted({t for k in I for t in REFS.get(k, []) if t not in I})
    return ents, cs


def about(*cs):
    inv = {c: {k for k in I if c in REFS.get(k, [])} for c in cs}
    small = min(inv.values(), key=len)
    ans = sorted(k for k in small if all(k in v for v in inv.values()))
    return ans, len(small)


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
    elif a == "top":
        e, c = top()
        print(f"入口 {len(e)} 件:\n" + "\n".join(f"  {I[k]['is']}\t{k}" for k in e) + f"\n概念 {len(c)} 件: " + ", ".join(c))
    elif a == "about":
        ans, read = about(*sys.argv[2:])
        print("\n".join(line(k) for k in ans))
        print(f"読んだ記録 {read} 件、答え {len(ans)} 件")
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
