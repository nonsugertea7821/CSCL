# 限界の確認 #76・#77: 実験M の候補B の比較の対象と、評価した世界

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#76**: 候補B の比較の対象が、probe 上の対であること。実験M の probe は、参照（`sig_classes`）が同じ類とした組のすべてと、違う類とした組の抽出。この形の probe 上で規則が参照と一致したとき、probe の外の組について、規則と参照が食い違いうる形（規則が同じとし、参照が違うとした組だけ）を、Lean で述べ、証明する。probe の外で食い違う例があることも述べる。
- **#77**: 候補B を評価した世界が、d0 を除く世界であること。世界 base・d0・d1 のうち2つで規則が参照と一致しても、残りの1つで一致するとは限らないことを、Lean で述べ、証明する。

## 用語
- **probe**: 規則を評価した組（実験M の README）。
- **参照**: 型検査器の `sig_classes` の類。2つのノードが同じ類にあるかを返す関数。
- **規則の出力**: 候補B の規則が、2つのノードを同じ類とするか。

## 資料
実験M（`exp/m-sig-class-by-rules`）の README・結果・`cand_b.py`。

## 命題（`Statements.lean`）
#76:
1. `unprobed_disagreements_are_false_positives`: 参照が同じとした組がすべて probe に入り、probe 上で規則と参照が一致するなら、probe の外で規則と参照が食い違う組は、規則が同じとし、参照が違うとした組だけ。
2. `outside_probe_can_disagree`: probe 上で一致し、probe の外で食い違う例がある。
#77:
3. `two_worlds_do_not_decide_third`: 3つの世界のうち2つで規則が参照と一致し、残りで一致しない例がある。

## 限界（先に書く）
- 命題は、規則の出力と参照を、2つのノードを入れて真偽を返す関数に抽象したもの。候補B の20の規則（clingo）との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim76_77_m/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim76_77_m/Proofs.lean       # 通る
```
