# 限界の確認 #78・#79・#80・#81・#84: 実験P6h・P17h・P2h の限界

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。#82・#83 は、この実験に含めない（P17h の `same`、P2h の乱数探索の定義を Lean に写す作業が要るため、別の実験で扱う）。

## 確かめる限界
- **#78**: N の値の範囲が、探索した N の最大値までであること。有限の一覧 U の上で、増える方向にだけ動く更新を繰り返すと、更新が変えなくなる段 N は、U の大きさ以下であること（探索した N の最大値によらない上界）を、Lean で述べ、証明する。
- **#79**: 比べた対象が、Lean の半素朴評価 `sn` の内側の定義であること（Python の `evaluate` との対応の外）。実装の更新関数がモデルの更新関数と一点ごとに等しければ、繰り返しの各段が等しいこと、一点ごとに等しいと言えない2つの更新関数は、極限が同じでも段ごとには違いうることを、Lean で述べ、証明する。
- **#80**: `Tainted` が十分条件であること。`Tainted` に入る関係の文でも、一階の論理の帰結であるものがあることを、Lean の小さなモデルで述べ、証明する（`Tainted` は必要条件ではない）。
- **#81**: 対応づけの範囲が、Lean の定義の内側であること（実験H の 54.3% と Python 実装との対応の外）。規則の集合に対する述語の該当数が、述語が規則ごとに等しいなら等しいこと、1つの規則で述語が違えば該当数が違いうることを、Lean で述べ、証明する。
- **#84**: 持ち上げを調べた範囲が、1つの類に入る変数が3つ以下の場合であること。類の大きさ m の中に、互いに ≠ の k 個の変数を別々の元に割り当てる持ち上げが存在することと、k ≤ m が同値であることを、k の大きさによらず、Lean で述べ、証明する。

## 用語
- **更新関数**: 規則を1段適用して、導かれた文の集まりを返す関数（実験P6 の `stepK`）。
- **増える方向にだけ動く**: 集まり s の文は、更新後の集まりにも入る。
- **持ち上げ**: 併合した世界の、類に入る変数に、類の元を割り当てて、規則の ≠ がすべて成り立つようにすること（実験P2h の V3）。

## 資料
実験P6h-b・P6h-c・P6h-d（`exp/p6h-terminates-neq-count`、`exp/p6h-semi-naive-neq-count`、`exp/p6h-closed-world-neq-count`）、実験P2h（`exp/p2h-merge-neq-count`）、#33 のコメント。

## 命題（`Statements.lean`）
#78: `stabilizes_by_card`。#79: `iterates_eq_of_step_eq`、`limits_agree_stages_differ`。#80: `tainted_not_necessary`。#81: `coverage_eq_of_agree`、`coverage_differs`。#84: `liftable_iff`。

## 限界（先に書く）
- 命題は、更新関数・文の集まり・規則の集合・類を、最小の形（関数、真偽の関数、自然数）に抽象したもの。実験P6h・P17h・P2h の Lean の定義、Python の実装との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim78_84_p6h/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim78_84_p6h/Proofs.lean       # 通る
```
