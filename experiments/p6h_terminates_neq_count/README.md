# 実験P6h-b: 有限の世界で、≠・個数の限定を含む評価器が有限回で止まる（issue #33）

事前登録。この README と `Statements.lean`（証明は `sorry`）が最初の commit。証明と結果は後の commit。判定は人が行う。

## 調べたこと
実験P6g（`exp/p6g-terminates`）は、文の全体が有限（すべての文が1つの一覧 U に載る）なら、naive 評価の1層（`stepK` の繰り返し）が有限回で変わらなくなることを証明した。実験P6h-a（`exp/p6h-eval-neq-count`）が、`stepK` を、≠（`neq`）・個数の限定（`cnt`）を含む規則に拡張した。拡張した `stepK` でも、P6g の命題が成り立つかを調べる。

## 命題（Statements.lean）
`P6h_terminates`: P6g の命題と同じ形。定義は P6h-a のもの。

## 手順
P6g の `Proofs.lean`（補題 `prop_stab`・`list_stab`）と、`G_mono`（段が単調に増える）を、拡張した `stepK` の上で証明する。`stepK` は `F r a b ∨ …` の形で、F を含むので、単調性は前提の中身（neq・cnt）によらない見込み。通らないときは、CLAUDE.md の手順1〜5。

## 範囲
P6e（半素朴評価）、P17（閉世界への依存）、P2（併合との交換）は別の実験。
