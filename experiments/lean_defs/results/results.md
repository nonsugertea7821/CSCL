# 結果: 解釈と規範の Lean での証明

## 調べたこと
CSCL の定義（解釈の要請 Q6〜Q8、規範の N1・N2、影響範囲）から導ける命題を、Lean で証明できるかを調べた。

## 世界の作り方・資料
Lean 4（v4.37.1、Mathlib なし）。ファイル 3 つ: `Interp.lean`、`Norm.lean`、`Reach.lean`。記号は node:mem_o_lean_286 の定義に合わせた。

## 規模
定理 7、ファイル 3（各 50〜80 行）。CSCL の世界のデータ（284 ノード）と Lean の定理の結びつきは、node:mem_o_lean_291 で作る。

## 語ごとの答え
| 命題 | ファイル | 結果 |
|---|---|---|
| Q6 ∧ Q7 ∧ Q8 ⇒ 命名のある語と類の間に全単射がある | Interp.lean `bijection_of_Q` | 証明できた |
| 全単射 g があれば Q6 ∧ Q7 ∧ Q8 | Interp.lean `Q_of_bijection` | 証明できた |
| 扇出 ≤ b ⇒ n 歩以内に届く先の列の長さ ≤ S b n | Norm.lean `reach_length_le` | 証明できた |
| 影響範囲の例: 扇出 ≤ 1 の点集合で、参照される先 0 を参照する点が N − 1 | Norm.lean `hub_fanout_le_one`、`hub_impact` | 証明できた |
| 非巡回なら、推移閉包で届く先は d 歩以内の先に入る | Reach.lean `mem_reach_of_reaches` | 証明できた |
| N1 ⇒ N2（階数 ≤ d の x で、届く先の列の長さ ≤ S b d） | Reach.lean `N1_implies_N2` | 証明できた |

反例を作った命題と、判定できなかった命題は、なし。

## 読めること
- 確かめたこと: 6 つの命題（定理 7）すべて、`sorry` なしで Lean が通った。
- 確かめたこと: 影響範囲の例（hub）で、N1（扇出 ≤ 1）を満たしても、参照される側の閉包は N − 1 になる。N1 が上限を与えるのは、読む範囲 R(x) であり、影響範囲の上限は N1 の外にある。
- 確かめたこと: Mathlib なしで、全単射の定義 3 つ（Inj、Surj、Bij）を自前で置いて証明できた。
- 私の読み: Q6〜Q8 は、辞書が、命名のある語と、式の類の間の全単射であることと同じ内容である。

## 限界
- N1 から N2 を導く範囲（非巡回で階数 d 以下の参照グラフ）が限界であることを node:mem_o_lean_291 で Lean を用いて証明する。
- Q6〜Q8 と全単射の同値を示した範囲（κ が全射、すべての語に命名がある場合）が限界であることを node:mem_o_lean_291 で Lean を用いて証明する。
- Lean の定理と CSCL の世界のデータ（284 ノード）の結びつきの範囲（記号を合わせた手での対応）が限界であることを node:mem_o_lean_291 で Lean を用いて証明する。

## 突破口
解釈の要請 3 本は、辞書が類との全単射であることと同値で、Lean で証明できた。規範の上限 S b d は、扇出の上限と階数から導ける。

## 記録の場所
ブランチ `exp/lean-defs`、`experiments/lean_defs/`（Interp.lean、Norm.lean、Reach.lean、README.md、results/）。
