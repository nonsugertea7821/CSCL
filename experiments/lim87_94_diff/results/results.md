# 限界の確認 #87〜#94 結果: 差分検査（#36）の探索の範囲

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
差分検査（Python の `evaluate`・`sim.py`・`runtime.py`・Lean の計算できる評価器の突き合わせ）の探索の範囲8つ（標本、頭の数、突き合わせの相手、個体の種類、`new` の束縛、世界の大きさ、食い違いの原因を見た範囲、閉世界）それぞれについて、範囲の内側の一致と、範囲の外側の食い違いが、最小の抽象の上で共存するか。範囲を広げたとき何が決まるか。

## 世界の作り方・資料
#36 のコメント3つ（`exp/diff-p6-evaluator`、`exp/diff-sim-runtime`、`exp/diff-p6h-count-multihead`）の言明を、2つの評価関数と、世界・規則の入力（事実の真偽の列、頭の数、個体の種類の列、束縛先、3値の文の値）に抽象し、Lean に書いた（`Statements.lean`）。

## 規模
Lean の定義 10、命題 15（`Proofs.lean`、`sorry` なし）。世界・規則の大きさは、命題ごとに任意か、具体例。

## 語ごとの答え
| 限界 | 命題 | 内容 | 依存する公理 |
|---|---|---|---|
| #87 | `sample_agrees` | 長さ 3 の全世界（8 つ）で、2つの評価器は一致する | なし |
| #87 | `sample_not_global` | 標本の外に、食い違う世界がある（真が 4 つ） | なし |
| #92 | `agree_up_to_size` | 大きさ n ≤ 3 のすべての世界で一致 | propext、Quot.sound |
| #92 | `differ_at_next_size` | 大きさ 4 の世界に、食い違う世界がある | propext |
| #88 | `agree_on_single_head` | 頭が 1 つ以下の規則で、Lean と Python の評価は一致 | propext、Quot.sound |
| #88 | `differ_on_multihead` | 頭が 2 つの規則で食い違う | なし |
| #93 | `mismatch_iff_multihead` | 食い違うのは、頭が 2 つ以上の規則のとき、かつそのときに限る | propext、Classical.choice、Quot.sound |
| #89 | `agree_trans` | A = B と B = C が、ある世界の集まりで一点ごとに成り立てば、A = C | なし |
| #89 | `partner_alone_not_enough` | A = B だけでは、B と C の食い違いが残る例がある | propext、Quot.sound |
| #90 | `single_kind_agree` | 個体の種類が1つの世界で、種類を見る評価と見ない評価は一致 | propext、Classical.choice、Quot.sound |
| #90 | `multi_kind_differ` | 種類が複数の世界で食い違う | なし |
| #91 | `new_existing_only` | `new` を既存の個体に束縛すると、束縛先の数は既存の個体の数 | なし |
| #91 | `fresh_adds_one` | 新しい個体を許すと、束縛先が 1 つ増える | propext |
| #94 | `agree_on_stated` | 述べた文（真・偽）について、閉世界と開世界の否定の評価は一致 | propext |
| #94 | `differ_on_unstated` | 述べていない文について、閉世界と開世界の否定の評価は違う | propext |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 標本・世界の大きさ・規則の頭の数・個体の種類・`new` の束縛・閉世界は、それぞれ、範囲の内側で一致していても、外側で食い違う例が作れる。
- 食い違いの原因を、頭の数で特徴づけると、見た 5 件の外の食い違いも、同じ原因（頭が 2 つ以上）に帰る（この抽象の上で）。
- 突き合わせの相手の連鎖（Lean = `sim.py`、`sim.py` = `runtime.py`）は、一点ごとの一致の合成で、Lean = `runtime.py` に伸びる。

## 限界
- 命題が、評価関数・規則・世界を、自然数・真偽の列に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim87-94-diff`、`experiments/lim87_94_diff/`（README、Statements.lean、Proofs.lean、results/results.md）。
