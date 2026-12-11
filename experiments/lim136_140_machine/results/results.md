# 限界の確認 #136〜#140 結果: 機械語の最初の実験AP（#43）と頭の層が違う規則（#32）の限界

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
#43 のコメント 7597565680 の限界4個と、#32 の限界1個それぞれについて、範囲の内側の結果と、範囲の外側で結果が変わりうることが、小さなモデルの上で、Lean の命題として成り立つか。

## 世界の作り方・資料
命令を番号、状態を（レジスタ、メモリ、フラグ）の組、概念を（リテラル、参照の列）、規則を（本体、頭の（層、事実）の列）として、Lean に書いた（`Statements.lean`）。#43・#32 の記述と照らした。

## 規模
Lean の定義 7、命題 9（`Proofs.lean`、`sorry` なし）。

## 語ごとの答え
| 限界 | 命題 | 内容 | 依存する公理 |
|---|---|---|---|
| #136 | `agreement_on_three_not_four` | 3つの命令で一致し、4つ目で一致しない例 | propext、Quot.sound |
| #137 | `register_view_loses_memory` | レジスタの像が同じで、メモリの像が違う2つの命令の例 | propext |
| #137 | `register_view_loses_flags` | レジスタの像が同じで、フラグの像が違う2つの命令の例 | propext |
| #138 | `bytes_match_meaning_differs` | バイト列が一致し、意味が一致しない例 | なし |
| #138 | `meaning_match_bytes_differ` | 意味が一致し、バイト列が一致しない例 | なし |
| #139 | `same_structure_violates` | 構造が同じ2つの異なる名前は `one_structure` に反する | propext |
| #139 | `different_structure_ok` | 構造が違う2つの異なる名前は `one_structure` に反しない | propext |
| #140 | `agree_when_no_mixed` | 頭の層が違う規則がなければ、層ごとの評価と頭ごとの評価は同じ事実を導く | propext、Classical.choice、Quot.sound |
| #140 | `mixed_rule_ignored` | 頭の層が違う規則があると、層ごとの評価はその規則を当てず、頭ごとの評価は当てる例 | propext、Classical.choice、Quot.sound |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 命令の照合は、3つで一致しても、他の命令の一致を決めない。
- レジスタだけの像は、メモリ・フラグへの効果を区別しない。
- バイト列と `as` の一致と、意味の一致は、どちらからも他方が決まらない。
- 構造が同じ2つの名前は `one_structure` に反し、構造が違えば反しない。
- 頭の層が違う規則がない体系では、2つの評価は同じ事実を導く。ある体系では、層ごとの評価はその規則を当てない。

## 限界
- 命題が、命令を番号、状態を（レジスタ、メモリ、フラグ）の組、規則を（本体、頭の（層、事実）の列）に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim136-140-machine-layer`、`experiments/lim136_140_machine/`（README、Statements.lean、Proofs.lean、results/results.md）。
