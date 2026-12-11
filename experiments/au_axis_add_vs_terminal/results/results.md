# 実験AU 結果: 軸を足す操作と区別の終点（案の対の比較、issue #47）

判定はしない（人が行う）。事前登録は README（commit 9eebf00）。手順は変えていない。

## 調べたこと
軸の形（S・N0・N1・I0・I1・I2）ごとに、(1) 軸の要素の識別（終点）が、どの軸どうしで同じか、(2) 軸名をその識別に置き換えたとき、現状（S）で別だった概念のノードが、`Twin`（式を最後まで展開して同じ）になるか、(3) 軸を使うと区別できる組の原因が、識別か、式の形（鍵の有無）かを、CMT の2つの世界で数えた。あわせて、Lean で、軸を足すことと終点の関係を4つの主張にして証明した。

## 世界の作り方・資料
- W0: CMT の現在の体系（`type_checker.build()` の `N`・`AX`）。
- W2: W0 に、軸 `dollar`・`euro`（`yen` と同じ定義）と、それを使う `money_usd`・`money_eur` を足した合成の世界（実験AD と同じ）。
- 形の識別は README の表のとおり。I0〜I2 は、個体の識別が同じなら使う側で同じ、と置いた計算で、検査器の挙動の測定ではない。

## 規模
W0: ノード 805、軸 12、軸を使うノードがある軸は 12（count 50、amount 11、truth 8、ratio 5、order 4、yen 3、days 2、text・sai・cm・people・hours 各 1）。W2: ノード 807、軸 14。S で `Twin` の概念のノードの組は、どちらの世界でも 0。

## 語ごとの答え
### (1)(2) 形ごとの、軸の識別と、S と比べて区別が失われた組
識別の種類は、軸の数（W0 は 12、W2 は 14）のうち、何種類に分かれるか。「同じ識別の軸」は、識別が同じで、見分けられない軸の組。「失われた組」は、S では別の類で、その形では同じ類になる概念のノードの組。S で同じ類で、その形で別の類になる組は、すべての形・世界で 0。

| 形 | W0 識別の種類 | W0 同じ識別の軸 | W0 失われた組 | W2 識別の種類 | W2 同じ識別の軸 | W2 失われた組 |
|---|---|---|---|---|---|---|
| S | 12 | なし | 0 | 14 | なし | 0 |
| N0 | 6 | {amount, count}、{cm, days, hours, people, sai, yen} | 0 | 6 | {amount, count}、{cm, days, dollar, euro, hours, people, sai, yen} | 3（money・money_eur・money_usd の3つの組） |
| N1 | 12 | なし | 0 | 14 | なし | 0 |
| I0 | 1 | 全12軸 | 1（accuracy と logit_margin） | 1 | 全14軸 | 4（上と同じ1組と、money の3つの組） |
| I1 | 11 | {days, hours} | 0 | 11 | {days, hours}、{dollar, euro, yen} | 3（N0 と同じ3組） |
| I2 | 12 | なし | 0 | 13 | {dollar, euro} | 1（money_eur と money_usd） |

`accuracy` は `axis: ratio`、`logit_margin` は `axis: order` で、ほかの式は同じ（`exp.yaml`）。

### (3) 軸ごとの、使うと区別できる組
全形・全世界で、「区別できる組」が 0 でなかった軸は count（2組）と amount（2組）だけ。その内訳は、どの形でも「識別による」0、「式の形（鍵の有無）による」2。ほかの10軸（W2 では12軸）は、すべて 0。

### (4) Lean（`Proofs.lean`、`sorry` 0）
| 主張 | 公理 |
|---|---|
| `same_below_twin`: 足した部分が x・y からたどれなければ、`Twin` は変わらない | propext |
| `refine_reaches_changed`: 足す前に `Twin`、足したあとに `Twin` でないなら、x か y からたどれるノードのどれかで、リテラルか参照が変わっている | propext、Classical.choice、Quot.sound |
| `same_atom_ref_twin`: リテラルが同じで参照のない2つの軸の要素を指す c と c' は `Twin`（N0・I0 の抽象） | propext |
| `diff_atom_ref_not_twin`: リテラルが違う e・e' を指す c・c' は `Twin` でない（S・N1 の抽象） | propext |
初回の証明に、`reach_mono` の変数名の取り違えがあった（`rename_i`）。直して、全て通った。

## 読めること
- S と N1 は、2つの世界で、概念のノードの同値が同じ（失われた組 0、軸の識別が全て別）。I2 は W0 で同じ。W2 では dollar と euro が同じ識別になり、money_eur と money_usd が `Twin` になる。
- N0 と I1 は、W2 の失われた組が同じ3組。識別が同じ軸の群は違う（N0 は {amount, count}、{単位軸8本}、I1 は {days, hours}、{dollar, euro, yen}）。
- I0 は、W0 の現在の体系でも、accuracy と logit_margin（ratio と order の違いだけ）を `Twin` にする。軸の識別が全て同じになるため。
- 軸を使うと区別できる組（(3)）は、この2つの世界では、式の形（鍵の有無）による2組ずつ（count と amount）だけで、識別による区別は 0。識別が効く例は、(2) の失われた組として現れる（accuracy/logit_margin、money 系）。
- Lean の 3 と 4 から、軸の要素に終点の違い（リテラルの違い）がなければ使う側は見分けられず、あれば見分けられる。足す操作が、終点を足す操作と一致するのは、軸の要素が終点の違いを持つ形（S、N1、I1 の kind が違う軸の間、I2）。この対応は、抽象の体系での主張で、検査器の実装との対応は証明していない。

## 限界
- 軸を使うノードの数（CMT の現在の体系で軸ごとに 1〜50、構造一致の概念のノードの組は 0 組）が限界であることを #56 で Lean を用いて証明する。
- I0〜I2 の識別を個体の識別を置いた計算で与えることが限界であることを #53 で Lean を用いて証明する。
- 軸ごとの測定が軸 A を1つだけ除く操作であることが限界であることを #59 で Lean を用いて証明する。

## 手順の開示
事前登録の前に `run.py` を1回走らせた。その数は README に開示した。

## 記録の場所
ブランチ `exp/au-axis-add-vs-terminal`、`experiments/au_axis_add_vs_terminal/`（README、run.py、Statements.lean、Proofs.lean、results/）。
