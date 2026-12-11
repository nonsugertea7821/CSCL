# 限界の確認 #71・#72: 実験B の軸の要素の数と、使う側の書き方

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#71**: 軸の要素の数が、1つ（円）であること。使う側の通過が、軸の要素の数に依らないこと、同じ定義のノードの軸の要素の数 n のとき、`one_structure` の誤りの数が n(n-1)（順序つきの組）になることを、Lean で述べ、証明する。
- **#72**: 使う側の書き方が、`axis`・`val`・`cmp`・`at`・`with` の5つであること。検査器が軸の名前を引く箇所を、引き方（`axes` 節から引く / ノードか個体から引く）の2つに分けたとき、通過が引き方だけで決まり、引き方ごとに使う側の書き方があることを、Lean で述べ、証明する。

## 用語
- **引き方**: 使う側の書き方が、軸の名前を引く先。`axes` 節（`axis`・`val`・`cmp`・`at`）か、ノード・個体（`with`）。

## 資料
実験B（`exp/ax-axis-node-usage`）の結果、検査器 `cscl/bootstrap/type_checker/type_checker.py`（`self.AX` を引く箇所）。#66〜#68（`exp/lim66-68-az`）の `accepts` と同じ抽象。

## 命題（`Statements.lean`）
#71:
1. `worldOk_replicate`: 軸の要素が n 個（n ≥ 1）、すべて同じ形のとき、使う側の通過は、1つのときと同じ。
2. `identical_nodes_errors`: 同じ定義のノードの軸の要素 n 個の構造一致の順序つきの組は n(n-1)。
#72:
3. `accepts_eq_lookup`: 通過は、引き方だけで決まる。
4. `each_lookup_has_use`: 2つの引き方のどちらにも、5つのうちの使う側の書き方がある。

## 限界（先に書く）
- 命題は、検査器が軸を引く箇所を、引き方の2つに抽象したもの。検査器の実装との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim71_72_b/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim71_72_b/Proofs.lean       # 通る
```
