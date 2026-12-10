# 実験P6h-a: 評価器（P6d）を、≠・個数の限定を含む規則に拡張する（issue #33）

**事前登録。** 
## 調べたこと
実験P6 の P6d（評価器 `evalLvl` は、層ごとの完全モデル `lvl` を計算する）が、実験P6f の ≠・個数の限定（`neq`・`cnt`）を含む規則でも成り立つか。
## 命題（Statements.lean、証明は sorry）
`P6h_eval`: Strat と Bounded のもとで、`evalLvl P st K = lvl P st K`。評価器の1段 `stepK` は、肯定・否定の前提に加えて、`neq`（v x ≠ v y）と `cnt`（今の F で個数が n 個以下）を満たす束縛で頭を足す。
## 手順
P6f の Proofs.lean（`DerL`・`lvl` の補題）に、P6 の P6d の節を移し、neq・cnt の場合を足して Lean（標準ライブラリのみ）で証明する。通らないときは、CLAUDE.md の手順1〜5。
## 範囲
P6e（半素朴評価）、P6g（有限性）、P17、P2 の拡張は、別の実験に分ける（issue #33）。
## 注記
Proofs.lean は、この README・Statements.lean より先に下書きが通っていた。事前登録の commit は、通った証明の定義と命題から作った（証明の本体は、次の commit）。
