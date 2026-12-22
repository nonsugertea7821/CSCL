# 結果: 割り当ての一意性（Lean）

記録: node:mem_t_assign_unique。実行: `lean Proofs.lean`（Lean 4.37.1、Mathlib なし）。

## 調べたこと
事前登録（`README.md`、`Statements.lean`）の 4 命題。

## 世界
構造は `Fin n`、辞書は (語, 構造) の対のリスト。一意は「1 語は 1 構造、1 構造は 1 語」。

## 結果
4 命題すべてを証明した。反例を作った命題と、判定できなかった命題は、どちらも 0 件。

| 命題 | 内容 | 使った公理 |
|---|---|---|
| `extend_unique` | 使われていない語と、語の無い構造の対を足しても、一意のまま | propext |
| `total_extension` | 一意な辞書は、元の対を残して、一意で全域な辞書に拡張できる | propext, Classical.choice, Quot.sound |
| `two_assignments` | 構造が 2 個以上なら、一意で全域な、異なる辞書が 2 つある | 同上 |
| `outside_collapse` | 構造が 2 個以上なら、体系の外の対応で、異なる 2 語が同じ対象を指すものがある | 同上 |

## 読めること
- 体系の内側では、その時点の構造を、いつでも一意に割り当てられる（1、2）。
- どの割り当てを選ぶかは、一意性の要請だけからは定まる範囲の外にあり、辞書（人との合意）が決める（3）。
- 一意性の検査に合格しても、体系の外の対象の側では、2 語が同じ対象を指しうる（4）。node:mem_q_closed_boundary が述べた、保証の範囲の境界に当たる。
- 3 と 4 は初等的な命題である。
- 事前登録の外で `family_extension` を足した: 言語と型ごとに辞書と構造の数が違う族でも、全体を一度に拡張できる。事前登録で限界に置いた「辞書 1 冊、構造の型 1 つ」は、この命題で解消した（node:mem_t_assign_family）。

## 記録の場所
`experiments/assign_unique/`（`README.md`、`Statements.lean`、`Proofs.lean`）。
