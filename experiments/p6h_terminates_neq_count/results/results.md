# 実験P6h-b 結果: ≠・個数の限定を含む評価器の有限性（issue #33）

1. **調べたこと**: 文の全体が有限（すべての文が1つの一覧 U に載る）なら、≠（`neq`）・個数の限定（`cnt`）を含む規則でも、評価器の1層（`stepK` の繰り返し）が有限回で変わらなくなり、極限 `closeK` がその段と一致するか。
2. **資料**: `Statements.lean`（事前登録、定義は P6h-a と同じ）、`Proofs.lean`（証明）。P6g の補題 `prop_stab`・`list_stab` をそのまま使い、`iter_succ'`・`G_mono` を拡張した `stepK` の上で証明した。Lean 4.36、標準ライブラリのみ。
3. **規模**: 命題 1、補題 4（`iter_succ'`、`G_mono`、`prop_stab`、`list_stab`）。
4. **語ごとの答え**:

| 命題 | 結果 |
|---|---|
| P6h_terminates（≠・個数の限定を含む規則で、有限の文の全体の上の `closeK` は有限段 N で一致する） | 証明できた |

5. **読めること**:
   - `sorry` なし。`#print axioms P6h_terminates` は `propext`・`Classical.choice`・`Quot.sound` のみ。
   - 証明は、P6g の証明と同じ形。`G_mono`（段が単調に増える）は、`stepK F r a b` が `F r a b ∨ …` の形であることだけを使う。neq・cnt の前提の中身（個数の判定が F の増加で偽に変わりうること）は使わない。
6. **限界**: N の上限は示していない。有限性は一覧 U の存在として置いた（型が有限なら取れることは示していない）。naive 評価についてで、半素朴評価（P6e）、閉世界への依存（P17）、併合との交換（P2）は含まない。`stepK` が F に対して単調でない（個数の限定は F が増えると偽になりうる）ことは、この命題の範囲では問題にならない（段の集まりが増えることだけを使う）。
7. **記録の場所**: ブランチ `exp/p6h-terminates-neq-count`、`experiments/p6h_terminates_neq_count/`。
