# 実験 P6g: 有限の世界で評価器が有限回で止まる

issue #31（マイルストーン M1）。ブランチ `exp/p6g-terminates`（`exp/p6-perfect-model` から分岐）。

## 調べること
文の全体が有限（要素の型と関係の名前の型が有限で、すべての文が1つの一覧 U に載る）なら、実験P6 の評価器の1層（`stepK` の繰り返し）が、ある段 N から変わらなくなり、極限 `closeK` が N 段目と一致する（型検査器の `evaluate` が止まる）ことを証明する。

## 範囲
naive 評価（実験P6 の `evalLvl`）。半素朴評価は #29。有限性は、一覧 U による。

## 手順
`Statements.lean`（最初の commit、`sorry`）→ `Proofs.lean` → `results/results.md`。通らないときは CLAUDE.md の手順。

## 測る量
`sorry` を含まずに通った命題の数。反例を作った命題と判定できなかった命題の数。閾値は置かない。
