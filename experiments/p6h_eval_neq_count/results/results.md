# 実験P6h-a 結果: 評価器（P6d）の ≠・個数の限定への拡張（issue #33）

## 調べたこと
P6d（評価器 `evalLvl` が層ごとの完全モデル `lvl` を計算する）が、`neq`・`cnt` を前提にもつ規則でも成り立つか。

## 資料
実験P6f の定義（`ALit` に `neq`・`cnt`、`CntLe`、`DerL`、`lvl`）と、実験P6 の評価器（`stepK`・`closeK`・`evalLvl`）。`stepK` に、`neq`（v x ≠ v y）と `cnt`（今の F で個数が n 個以下）を足した。

## 規模
Proofs.lean 約 480 行。標準ライブラリのみ、`sorry` 0。

## 語ごとの答え
| 命題 | 結果 |
|---|---|
| P6h_eval（`evalLvl P st K = lvl P st K`、Strat・Bounded のもと） | 証明できた。`#print axioms` は propext、Classical.choice、Quot.sound のみ（実行して確認） |

証明で足した箇所: `exists_uniform`（neq・cnt の前提は上界に影響しない）、`closeK_char` の前向き（cnt は `cnt_mono` で F から Lo へ）と後向き（cnt は `G_low` で今の F から Lo へ）。

## 読めること
- P6d の証明は、P6f の `cnt_mono` と層の条件（cnt は否定と同じく、頭の層より低い層の関係）を使って、neq・cnt の場合を足すだけで通った。
- 手順4・5（命題が偽、判定できなかった）には進んでいない。

## 限界
- 命題は、evalLvl（naive 評価）についてである。半素朴評価（P6e）、有限性（P6g）、P17、P2 の拡張は、この実験の範囲外（issue #33 に残る）。
- Python の評価器（`type_checker.py`）との対応は、証明していない。
- 事前登録の commit は、証明の下書きが通ったあとに作った（README の注記）。

## 記録の場所
ブランチ `exp/p6h-eval-neq-count`、`experiments/p6h_eval_neq_count/`。
