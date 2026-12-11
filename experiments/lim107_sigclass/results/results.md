# 限界の確認 #107 結果: `sig_classes`（実装）と `Twin` が同じ同値を与えることの確認（#39）

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
`sig_classes` の分割の細分を `Sys`（リテラルと参照の列）の上に書いたとき、(a) 参照の並びを順序つきで見る細分は、停止した段で `Twin` と同じ同値を与えるか、(b) 参照の並びを昇順に並べて比べる細分（`sig_classes` の `sorted(canon(v))`）は `Twin` と同じ同値を与えるか。

## 世界の作り方・資料
実験AF の `Sys`・`IsBisim`・`Twin`・`Dist` と、分割の細分 `E`（順序つき）、挿入ソートで並べる細分 `uCls`（類の番号は、同じ鍵のノードのうち最初のノードの位置）を、Lean に書いた（`Statements.lean`）。(b) の世界は、ノード 0（リテラル 0、参照 [1, 2]）、3（リテラル 0、参照 [2, 1]）、1（リテラル 1）、2（リテラル 2）。

## 規模
Lean の定義 9、命題 5（`Proofs.lean`、`sorry` なし）。(b) の世界は 4 ノード。

## 語ごとの答え
| 限界 | 命題 | 内容 | 依存する公理 |
|---|---|---|---|
| #107 | `twin_iff_no_witness` | `Twin` は、どの深さにも区別の証拠（`Dist`）がないことと同値（実験AF の命題 1 を、この実験の定義で再び証明した） | propext、Classical.choice、Quot.sound |
| #107 | `E_succ_iff_dist` | 分割の細分の第 k+1 段の同値は、深さ k までの区別の証拠がないことと同値 | propext、Classical.choice、Quot.sound |
| #107 | `stable_on_nodes_is_twin` | 参照が n 個のノードの中に閉じている世界で、第 k+1 段と第 k 段が n 個のノードの上で同じになったら、第 k 段は `Twin` と同じ | propext、Classical.choice、Quot.sound |
| #107 | `refinement_terminates` | 同じ世界で、第 k+1 段と第 k 段が同じになる k が、n·n 以下で見つかる | propext、Classical.choice、Quot.sound |
| #107 | `unordered_differs_from_twin` | 参照の並びを昇順に並べて比べる分割の細分は、4ノードの世界で、`Twin` でない2つ（0 と 3）を同じ類に入れる（3 段で止まる） | propext、Classical.choice、Quot.sound |

反例を作った命題: `unordered_differs_from_twin`。判定できなかった命題は、なし。

## 読めること
- 順序つきの細分は、n 個のノードの世界で n·n 段以内に停止し、停止した段の同値は `Twin` と一致する。
- 参照の並びを昇順に並べて比べる細分は、参照の並びが違うだけの2つ（0 と 3）を同じ類に入れ、`Twin` は入れない。`sig_classes` と `Twin` の一致は、並べ替えで変わらない世界の上の一致である（#36 の差分検査が確かめた範囲）。
- #109 の `positional_vs_unordered` と同じ現象を、`sig_classes` の形（昇順の列、番号の付け直し）で確かめた。

## 限界
- 命題が、`sig_classes` を、`Sys` の上の分割の細分（類の番号の付け直しを除く）に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim107-sigclass`、`experiments/lim107_sigclass/`（README、Statements.lean、Proofs.lean、results/results.md）。
