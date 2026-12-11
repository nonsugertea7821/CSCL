# 限界の確認 #60・#61: 実験AW の候補の法則の集合と、再生

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#60**: 候補の法則の集合 α・β が、表示語と私の読みで選んだ2つであること。法則が読む関係の族（実験AW の推移的な読みの census）から候補の集合を導く規則を置き、導かれる集合と α・β の関係を、Lean の命題として述べ、証明する。
- **#61**: 再生が、保存された結果を読む形であること。保存された結果を読む再生は、検査器が変わっても同じ値を返し、検査器を走らせ直す再実行は違う値を返しうる。それを、Lean の命題として述べ、証明する。

## 用語
- **推移的な読み**: 法則が `assume`・`require`・`derive` に書く関係と、その関係を導く規則が読む関係を、たどって集めた関係の族（実験AW の `census_transitive.json` の `candidates`）。
- **導く規則**: 族の集合 F について、推移的な読みが F に含まれる法則を、候補とする規則（`derived F`）。

## 資料
実験AW（`exp/aw-distinction-from-axioms`）の `results/census_transitive.json` の `candidates`（候補 8 つの推移的な読み）: one_structure → {構造の類}、single → {}、monotone・one_name・at_axis → {含意, 継承の鎖, 軸}、specific → {継承の鎖, 軸}、narrow_from・narrow_to → {種類, 継承の鎖}。

## 命題（`Statements.lean`）
1. `alpha_not_derived`: どの族の集合 F（族 5 つの部分集合 32 通り）についても、`derived F`（候補 8 つのうち、読みが F に含まれる法則）は、α = {one_structure, single, monotone} に等しくない。
2. `beta_derived`: ある F について、`derived F` は β（候補 8 つ）に等しい。
3. `derived_monotone`: F ⊆ F' なら、`derived F` ⊆ `derived F'`（導く規則は、F について単調）。
4. `replay_checker_invariant`: 保存された結果を読む再生は、検査器 c と c' が同じ世界 w で違う結果を返すとき（`c w ≠ c' w`）でも、保存した結果が同じなら同じ値を返す。検査器を走らせ直す再実行は、違う値を返す。

## 限界（先に書く）
- 命題は、census の値（候補 8 つの推移的な読み）を固定した抽象の上のもの。census 自体が、法則の識別子の検索と私の読みによる点は、`census_transitive.json` の作り方に依る。
- 命題 4 は、再生と再実行の定義の違いを述べるもの。実験AW の再生が実際に検査器の実行と一致するかは、実験G（#56）の R0 の再現（AL2 の保存結果と再実行が一致）が示す事実で、この命題からは導かない。

## 使い方
```
/root/.elan/bin/lean experiments/lim60_61_aw/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim60_61_aw/Proofs.lean       # 通る
```
