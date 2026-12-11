# #159・#160・#161 結果: 法則の分化の実験（#154・#155）で確かめた3つの量

判定はしない（人が行う）。事前登録は README と `Statements.lean`（最初の commit）。手順の変更はない。

## 調べたこと
issue #153 の下の実験（#154・#155）の限界の3つを、Lean の命題として述べ、証明した。
- #159: 分化した法則の概念の数が、constraint_law・derivation_law・unique_law の3つであること。
- #160: 概念の名前と、規則の中身の対応を検査する法則の数が 0 であること。
- #161: 宣言から規則を導く形で、関係の位置に書ける変数の数が 0 であること。

## 世界の作り方・資料
- #159: 法則を（先頭の動詞: 導く・求める・掛かる、求める文の形: `same`・`r_differ`・それ以外）の `Law` に抽象した。3つの概念を、この2つの値の述語として定義した（`derivation_law` = 導く、`constraint_law` = 求める、`unique_law` = 求めて `same`）。一意性の要請の仲間 `one_name`（`r_differ` を求める）と `law_given` を定義した。
- #160: 概念 3 つと、名前と中身の対応 `fits`、検査器の読み `accept`（概念の名前から独立）を定義した。食い違う法則 `dax_bad`（`unique_law` と名乗って求める文が `same` でない）と `dax_bad2`（`derivation_law` と名乗って求める文を持つ）を置いた。
- #161: 関係の位置に書ける項を定数だけの `RelTerm` とし、動詞の事実の表（`fact_verb`・`fact_from`・`fact_to` の3つの関係）と、関係の位置に変数を書く形 `holdsVar`、3つの関係の文で書き直した形 `holdsReified` を定義した。

## 規模
Lean の定義 25、命題 12（`Proofs.lean`、`sorry` なし）。先頭の動詞 3 × 求める文の形 3 = 9 の組。小さい。

## 語ごとの答え
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `L159.classes_card` | 先頭の動詞 × 求める文の形の組は 9 | なし |
| `L159.oneName_not_unique` | `one_name` は `constraint_law` に属し、`unique_law` に属さない | なし |
| `L159.lawGiven_uncovered` | `law_given` は3つの概念のどれにも属さない | なし |
| `L159.uncovered_exists`・`uniqueFamily_outside` | 3つの概念に覆われない組がある。求める法則で `unique_law` に属さないものがある | なし |
| `L160.accept_ignores_concept` | 検査器の読みは、概念の名前によらない | なし |
| `L160.mismatch_accepted`・`mismatch_accepted2` | 名前と中身が食い違う2つの法則は、受理される | なし |
| `L160.no_correspondence_check` | 名前と中身の対応を検査する法則の数は 0 | なし |
| `L161.relPos_zero` | 関係の位置に書ける変数の数は 0 | なし |
| `L161.reified_eq`・`reified_example` | 3つの関係の文で書く形は、関係の位置に変数を書く形と同じ文を表す。例: 動詞 7 の事実 R(1, 2) | なし |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- #159: 足した3つの概念は、先頭の動詞 × 求める文の形の 9 組のうち、導く法則と、求める法則と、求めて `same` の法則を覆う。`law_given` は覆われない。`one_name` は `constraint_law` に属し、`unique_law` に属さない。
- #160: 検査器の読みは概念の名前から独立なので、名前と中身が食い違う法則も受理される。対応を検査する法則は 0 件。
- #161: 関係の位置に変数を書けない形でも、3つの関係の文に書き直せば、動詞を変数のように扱う規則を同じ意味で書ける。

## 限界
- 命題が、法則を（先頭の動詞、求める文の形）に、検査器の読みを概念の名前から独立な関数に、動詞の事実の表を3つの関係に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim159-161-law-forms`、`experiments/lim159_161_forms/`（README、Statements.lean、Proofs.lean、results/results.md）。
