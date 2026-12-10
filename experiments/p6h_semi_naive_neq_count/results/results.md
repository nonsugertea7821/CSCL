# 実験P6h-c 結果: ≠・個数の限定を含む規則での、半素朴評価と naive 評価の一致（issue #33）

1. **調べたこと**: ≠（`neq`）・個数の限定（`cnt`）を含む規則（P6h-a の `stepK`）でも、半素朴評価（増えた文 Δ に当たる前提をもつ規則だけを当てる）の F が naive 評価の `stepK` の n 段目と、Δ が n+1 段目で新しく増えた文と、一致するか。したがって極限が `closeK` と一致するか。
2. **資料**: `Statements.lean`（事前登録）、`Proofs.lean`（証明）。P6e の `Proofs.lean` の構造を、`headOf`・`headOfΔ` に neq・cnt を足して拡張した。Lean 4.36、標準ライブラリのみ。
3. **規模**: 主定理 2（`P6h_semi_naive`、`P6h_semi_naive_limit`）、補題 5（`iter_succ'`、`G_mono`、`CntLe_anti`、`CntLe_congr`、`G_succ`）。
4. **語ごとの答え**:

| 命題 | 結果 |
|---|---|
| P6h_semi_naive（段ごとの F と Δ の一致） | 証明できた |
| P6h_semi_naive_limit（極限が `closeK`） | 証明できた |

5. **読めること**:
   - `sorry` なし。`#print axioms` は 2 つとも `propext`・`Classical.choice`・`Quot.sound` のみ。
   - P6e の証明から増えた論点は、個数の限定が集まりの増加について反単調であること（`CntLe_anti`: 集まり R が R' に含まれ、R' で個数が n 個以下なら R でも n 個以下）。Δ に当たる前提を持たない当てはめが前の段で導かれていることを言うところで、cnt を前の段 F_n に移すために使った。≠ は集まりによらないので、そのまま通った。
   - 否定の前提と個数の限定の前提は、集まりが増えると偽に変わりうる（どちらも反単調）。この命題は層別を仮定していない（`hs` なし）。
6. **限界**: 半素朴評価の `sn` の定義は P6e のもので、Python の `evaluate`（頭の層が同じ規則だけを1つの層で当てる）との対応は、この命題の範囲外。有限性（P6h-b）、閉世界への依存（P17）、併合との交換（P2）は含まない。
7. **記録の場所**: ブランチ `exp/p6h-semi-naive-neq-count`、`experiments/p6h_semi_naive_neq_count/`。
