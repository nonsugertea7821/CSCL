# 限界の確認 #76・#77 結果: 実験M の候補B の比較の対象と、評価した世界

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
- **#76**: probe 上で規則が参照と一致したとき、probe の外の組について、何が言えるか。
- **#77**: 3つの世界（base、d0、d1）のうち2つで規則が参照と一致したとき、残りの世界について何が言えるか。

## 世界の作り方・資料
規則の出力と参照を、2つのノードの番号を入れて真偽を返す関数に抽象し（`Statements.lean`）、probe を組の列、世界を関数の組とした。実験M（`exp/m-sig-class-by-rules`）の probe は、参照が同じ類とした組のすべてと、違う類とした組の抽出。

## 規模
Lean の定義 2、命題 3（`Proofs.lean`、`sorry` なし）。

## 語ごとの答え
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `unprobed_disagreements_are_false_positives` | 参照が同じとした組がすべて probe に入り、probe 上で一致するなら、probe の外の食い違いは、規則が同じとし、参照が違うとした組だけ | propext |
| `outside_probe_can_disagree` | probe 上で一致し、probe の外で食い違う例がある | propext |
| `two_worlds_do_not_decide_third` | 3つの世界のうち2つで一致し、残りで一致しない例がある | propext |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 実験M の probe の形（参照が同じとした組のすべてを含む）では、probe の外に出うる食い違いは、規則が同じ類とする側（偽陽性）に限られる。規則が別の類とすべき組を見逃す食い違いは、probe の外にも出ない。
- probe 上の一致は、probe の外の一致を導かない。偽陽性の例がある。
- base と d1 の一致は、d0 の一致を導かない。

## 限界
- 命題が、規則の出力と参照を、2つのノードの番号を入れて真偽を返す関数に抽象したものの上であることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim76-77-m`、`experiments/lim76_77_m/`（README、Statements.lean、Proofs.lean、results/results.md）。
