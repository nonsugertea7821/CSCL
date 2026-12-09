"""実験I I2・I6 の表を作る。使い方: python run_i2_i6.py <作業ディレクトリ> <出力する md>"""
import collections
import json
import sys
from pathlib import Path

D = Path(sys.argv[1])
world = json.load(open(D / "world.json"))
rels = world["rels"]
M = {tuple(f) for f in world["py"]}
meta = json.load(open(D / "variants_meta.json"))
md = ["# 実験I I2・I6 結果（自動生成）\n", "## I2 層の割り当てを変えた6通り",
      f"依存グラフ: 導く関係 {meta['導く関係']} 個、強連結成分 {meta['成分の数']} 個（否定・個数の辺が成分の中を通らないことを確かめた）。導く文が複数の規則は 0 件（規則を分けても規則の数は {meta['分けた規則の数']} のまま）。",
      "| 割り当て | M との差（M にだけ） | 割り当てにだけ | 文数 |", "|---|---|---|---|"]
for name, label in [("world", "型検査器が使う最小の層（実験G）"), ("world_var_min", "最小の層（規則を分けた写し）")] + [(f"world_var_r{k}", f"成分の位相順序（乱数の種 {k}）") for k in range(5)]:
    r = json.load(open(D / f"res_{name}.json"))
    L = {tuple(f) for f in r["facts"]}
    md.append(f"| {label} | {len(M - L)} | {len(L - M)} | {len(L)} |")

r = json.load(open(D / "res_world_posU.json"))
LU = {tuple(f) for f in r["facts"]}
H = json.load(open(D / "res_world_pos.json")) if (D / "res_world_pos.json").exists() else None
pos = json.load(open(D / "world_posU.json"))
cnt_m, cnt_u = collections.Counter(f[0] for f in M), collections.Counter(f[0] for f in LU)
md += ["", "## I6 否定の `same` を閉世界依存に数えない（P⁺ᵁ）",
       f"P⁺ᵁ の導く規則: {159 - len(pos['excluded'])} 件（実験H の P⁺ は 112 件）。除いた規則: {len(pos['excluded'])} 件。",
       f"M⁺ᵁ: {len(LU)} 文。M ∖ M⁺ᵁ: {len(M - LU)} 文。M⁺ᵁ にだけある文: {len(LU - M)}。",
       f"実験H の M⁺（30,835 文）との差: M⁺ᵁ にだけ ある文 {len(LU) - 30835 if len(LU) >= 30835 else 'M⁺ より少ない'}。"]
vs = collections.Counter(v["law"] for v in r["g3"])
md += [f"M⁺ᵁ での求める法則の違反: {len(r['g3'])} 件（違反を持つ法則: {dict(vs)}）。",
       "", "否定が `¬same` だけの導く規則（`sibling`）は、P⁺ᵁ に入れても、M⁺ᵁ の文が増えるかを、上の差で確かめた。",
       "", "関係ごとの M ∖ M⁺ᵁ（上位10）:", "| 関係 | M | M⁺ᵁ | M にだけ |", "|---|---|---|---|"]
for rel, n in sorted(((rr, cnt_m[rr] - cnt_u.get(rr, 0)) for rr in cnt_m), key=lambda x: -x[1])[:10]:
    md.append(f"| {rels[rel]} | {cnt_m[rel]} | {cnt_u.get(rel, 0)} | {n} |")
c = json.load(open(D / "res_world_ctrl.json"))
md += ["", "## 比較対象の世界（種に after(0,1)、after(1,0) を足した世界）",
       f"Lean の閉じた文: {c['leanTotal']}、違反: {collections.Counter(v['law'] for v in c['g3'])}"]
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md) + "\n")
print("\n".join(md))
