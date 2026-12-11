# 限界の確認 #107: `sig_classes`（実装）と `Twin` が同じ同値を与えることの確認（#39）

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
`sig_classes`（`cscl/bootstrap/type_checker/type_checker.py`）は、ノードを、式を最後まで展開した類に、分割の細分で分ける。#39 の実験AF は、構造一致（`Twin`、最大の双模倣）を定義した。両者が同じ同値を与えることの確認は、#36 の差分検査（有限の世界での一致）に依る。これを Lean の命題として述べ、証明する。

`sig_classes` のうち、参照の並びを順序つきで見る分割の細分（`E`。類の番号の付け直しを除く）を、`Sys`（リテラルと参照の列）の上に書き、`Twin` との関係を示す。

- `E_succ_iff_dist`: `E (k+1)` は、深さ k までの区別の証拠（実験AF の `Dist`）がないことと同値。
- `stable_on_nodes_is_twin`: 参照が n 個のノードの中に閉じている世界で、`E (k+1)` と `E k` が n 個のノードの上で同じになったら、`E k` は `Twin` と同じ。（`sig_classes` の停止の条件）
- `refinement_terminates`: 参照が n 個のノードの中に閉じている世界で、`E (k+1)` と `E k` が同じになる k が、n·n 以下で見つかる。
- `unordered_differs_from_twin`: 参照の並びを昇順に並べて比べる分割の細分（`sig_classes` の `sorted(canon(v))` に当たる）は、`Twin`（順序つき）と違う同値を与える世界がある（4ノード）。#109 の `positional_vs_unordered` と同じ現象を、`sig_classes` の形で確かめる。

## 限界（先に書く）
- 命題は、`sig_classes` を、`Sys` の上の分割の細分（類の番号の付け直しを除く）に抽象したもの。実装との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim107_sigclass/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim107_sigclass/Proofs.lean       # 通る
```
