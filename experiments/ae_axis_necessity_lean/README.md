# 実験AE: 軸の必要性・非同一視の主張を Lean で述べる（issue #39、#36）

事前登録。`Statements.lean`（主張、証明は `sorry`）と、この README が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 目的
実験AC・AD の「軸を除くと区別できなくなる」「既存の軸と同一視すると衝突する」を、Lean で、何を主張しているかとして書き、空の場合（担い手がない軸、ノードが0個の世界）の扱いを定理にする。言語側の検査（AC の T1・T2）と、Lean 側の主張の結果が一致することを、観察として記録する（#36 の方針）。

## 形式化（`Statements.lean`）
- 式 `Expr`: 軸以外の部分 `rest : Nat` と、軸の値 `ax : Nat → Option Nat`（軸の番号 → 値、使わなければ `none`）。
- 世界 `W : List Expr`。
- `strip A e`: 式から軸 A の値を除く。
- `Necessary W A`: ある2つのノード x ≠ y が、A を除くと同じ式になる（A を除くと、いま別の2つが区別できなくなる）。
- `merge A B f e`: 軸 A の値を、値の対応 f を通して軸 B に移す（B の値があれば B を優先）。
- `Collides W A B f`: A を B に移すと、いま別の2つのノードが同じ式になる。

## 主張
1. `necessary_uses`: `Necessary W A` ならば、A を使うノードが W にある。
2. `not_necessary_of_unused`、`not_necessary_nil`: A を使うノードがない世界、ノードが0個の世界では、`Necessary W A` は偽。
3. `necessary_mono`: W ⊆ W' で `Necessary W A` ならば `Necessary W' A`（足す変更で、必要性の根拠は消えない）。
4. `no_collision_of_unused`: A を使うノードがなければ、どんな B・f でも `Collides` は偽（A を使うノードがない軸は、何と同一視しても衝突しない。同じ区別だという結論が、空で成り立つ）。
5. `collides_uses`: f が単射なら、`Collides W A B f` ならば、A を使うノードと B を使うノードが、W にある。
6. 具体例（`model` と `truth`）: 3 つのノード（closed_world、perfect_world、stable_world）の世界で、
   - `model_necessary`: `Necessary W model`。
   - `model_not_truth`: 値の対応 f が {perfect, stable} から {false, true} への全単射（2通り）ならば、`Collides W model truth f`。

## 限界（先に書く）
- 値は `Nat`、軸は `Nat` の番号。ノードの親子（`extends`）、法則は入れない。式は「軸以外の部分」と「軸の値」だけ。
- `merge` は、A と B の両方を持つ式では B を優先する。CSCL の検査器の同一視の扱いと、この点が同じかは確かめていない。
- 具体例は、AC の T1・T2 の世界を抽象した3ノード。検査器の実結果との一致は、AC の結果の表と並べて、観察として記録する。
