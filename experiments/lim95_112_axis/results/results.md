# 限界の確認 #95〜#112 結果: 軸の同質性（#39）の実験AA〜AF の限界

判定はしない（人が行う）。事前登録は README（最初の commit）。#107 は、この実験に含めない（README に記載）。

## 調べたこと
#39 のコメントの実験AA・AB・AC・AE・AF・AD の限界17個（#107 を除く）それぞれについて、範囲の内側の結果と、範囲の外側で結果が変わりうること（または、範囲を広げても結果が変わらないこと）が、`Twin` と軸のノードの小さなモデルの上で、Lean の命題として成り立つか。

## 世界の作り方・資料
実験AF の `Sys`（リテラルと参照の列）と `Twin`（最大の双模倣）、軸のノードを（リテラル、軸、値）の組とするモデル、検査器が読む鍵の集合を読む関数、履歴を（パス、名前）の列とするモデルを、Lean に書いた（`Statements.lean`）。#39 のコメントの実験AA・AB・AC・AE・AF・AD の記述と照らした。

## 規模
Lean の定義 20、命題 25（`Proofs.lean`、`sorry` なし）。

## 語ごとの答え
| 限界 | 命題 | 内容 | 依存する公理 |
|---|---|---|---|
| #95 | `same_def_twin` | リテラルと参照が同じ2つのノードは `Twin` | propext |
| #95 | `structural_judgment_same` | `Twin` で変わらない判断は、その2つを分けない | propext |
| #95 | `meaning_not_structural` | `Twin` の2つで、意味の判断が違いうる例 | propext |
| #96 | `class_measure_misses_effect` | 軸を除いても類の数が変わらず、軸が違うために比べられない組がある例 | なし |
| #98 | `measure_world_dependent` | 同じ測定が、世界によって、差が 0 にも 0 でなくもなる例 | なし |
| #97 | `move_shifts_first_seen` | ファイルの移動で、パスごとの初出（3）が、名前ごとの初出（0）より遅い例 | なし |
| #99 | `unread_key_irrelevant` | 法則が読む鍵の外の鍵を替えても、法則の結果は変わらない | propext |
| #99 | `read_key_can_matter` | 読む鍵を替えると、結果が変わる例 | propext |
| #110 | `extra_key_changes_classes` | 鍵を足すと、類の数が変わる例 | なし |
| #100 | `scope_closed` | 2つの計算が範囲の内側で一致し、外側で食い違う例 | propext、Classical.choice、Quot.sound |
| #101 | `rewrite_world_dependent` | 同じ書き換えが、世界によって衝突を起こしたり起こさなかったりする例 | なし |
| #102 | `identify_unit_collides` | 換算で値を写す同一視が、単位の担い手で衝突する例（150 と 1） | なし |
| #102 | `identify_nonunit_no_collide` | 単位でない担い手では衝突しない例 | なし |
| #103 | `bijections_count` | 全単射の数は、2 値で 2、3 値で 6、4 値で 24 | なし |
| #103 | `noninjective_collides` | 全単射でない対応づけは、衝突を起こす例 | なし |
| #105 | `collides_mono` | 世界にノードを足しても、衝突は消えない | なし |
| #106 | `collides_iff_not_injOn` | 衝突は、書き換えが世界の上で単射でないことと同値 | propext、Classical.choice、Quot.sound |
| #104 | `refs_separate` | リテラルが同じで、参照先の構造が違えば `Twin` でない | propext |
| #109 | `positional_vs_unordered` | 参照の並びを順序つきで見ると `Twin` でなく、順序を除くと同じ並びになる例 | propext、Classical.choice、Quot.sound |
| #111 | `conv_ref_vs_literal` | 換算の数が同じリテラルでも、相手を参照にすると、相手の構造が違えば `Twin` でない | propext |
| #108 | `violations_mono` | 世界にノードを足しても、違反は消えない | なし |
| #108 | `one_name_only_violation` | `one_name` だけが落とす世界がある | なし |
| #112 | `twin_preserved_by_automorphism` | 自己同型で写る組の `Twin` は保たれる | propext |
| #112 | `no_automorphism_pair_differs` | 自己同型で写らない組は、`Twin` が違う例 | propext |
| 補助 | `twin_unfold` | `Twin` の展開（実験AF の命題 5） | propext |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 構造で決まる判断は、定義が同じ2つのノード（`count` と `amount`）を分けない。意味の判断は、この2つを分けうるが、構造の判断ではない。
- 類の数の差は、軸が比べるのを止める組（`at_axis` の効果）を測らない。測定は世界に依る。
- 検査器が読む鍵の外の鍵は、法則の結果を変えない。読む鍵なら変わる。
- 同一視の衝突は、書き換えが単射でないことと同値で、世界にノードを足しても消えない。換算で値を写す同一視は、単位の担い手で衝突する。
- 式の構成（参照、順序）を変えると、`Twin` が変わる。自己同型で写る組は、`Twin` が同じ。

## 限界
- 命題が、ノードを（リテラル、軸、値）の組、または `Sys`（リテラルと参照の列）に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim95-112-axis`、`experiments/lim95_112_axis/`（README、Statements.lean、Proofs.lean、results/results.md）。
