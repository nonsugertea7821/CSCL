# 限界の確認 #60・#61 結果: 実験AW の候補の法則の集合と、再生

判定はしない（人が行う）。

## 調べたこと
- **#60**: 候補の法則の集合 α・β が、表示語と私の読みで選んだ2つであること。census（推移的な読み）から導く規則 `derived F` を置き、導かれる集合と α・β の関係を調べた。
- **#61**: 再生が、保存された結果を読む形であること。保存結果を読む再生と、検査器を走らせ直す再実行の違いを調べた。

## 世界の作り方・資料
候補 8 つ（one_structure・single・monotone・one_name・specific・at_axis・narrow_from・narrow_to）の推移的な読みは、実験AW の `census_transitive.json` の `candidates` の値。族は 5 つ（構造の類、含意、継承の鎖、軸、種類）。族の集合 F は 5 ビット（32 通り）。α = {one_structure, single, monotone}、β = 候補 8 つすべて。

## 規模
族 5、候補の法則 8、族の集合 32 通り。

## 語ごとの答え
証明した命題（`Proofs.lean`、`sorry` なし）:

| 命題 | 内容 | 公理 |
|---|---|---|
| `alpha_not_derived` | どの F（32 通り）についても、`derived F` は α と等しくない | `propext` |
| `beta_derived` | F = 全族（31）で、`derived F` は β と等しい | なし |
| `derived_monotone` | F ⊆ F' なら `derived F` ⊆ `derived F'` | `propext`、`Quot.sound` |
| `replay_checker_invariant` | 検査器 c・c' が同じ世界で違う値を返すとき、保存結果を読む再生は同じ値、再実行は違う値 | なし |
| `derived_sets_count`（事前登録にない追加） | 32 通りの F が導く集合は、12 個の異なる集合 | なし |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- 推移的な読みから導く規則では、α は導かれない。one_structure（読みが「構造の類」）と monotone（読みが「含意・継承の鎖・軸」）を含む F は、one_name・at_axis・specific も含むので、single・one_structure・monotone だけの集合にならない。
- β は、全族を F に取ったときに導かれる（候補 8 つ全体）。
- 導く規則は F について単調で、F の 32 通りは 12 個の集合を導く。
- 再生は保存結果だけを読むので、検査器が変わっても値が変わらない。検査器を走らせ直す再実行は、変わった検査器の値を返す。実験G（#56）の R0 では、AL2 の保存結果と再実行が一致した（事実。この命題からは導かない）。

## 限界
- 命題が、census の値（候補 8 つの推移的な読み）を固定した抽象の上のものであることが限界であることを #42 で Lean を用いて証明する。
- 命題 `replay_checker_invariant` が、再生と再実行の定義の違いを述べるものであることが限界であることを #42 で Lean を用いて証明する。

**手順の開示**: `derived_sets_count`（異なる集合が 12 個）は、事前登録にない追加。最初の値を 6 と書いたが、`decide` が偽と示し、`#eval` で 12 を得て直した。

## 記録の場所
ブランチ `exp/lim60-61-aw`、`experiments/lim60_61_aw/`（README、Statements.lean、Proofs.lean、results/results.md）。
