# 一意性の要請の経路の比較: ノードの側 14 本と、法則の側の 2 案

事前登録は README.md（commit `f83d1a1`）。手順の追加が 1 つある（README の「手順の追加の記録 1」。一次実行で、構造が同じ法則の組が 0 組だったので、拾う力を確かめる対照を足した）。判定はしない（人が行う）。

## 調べたこと
(A) ノードの側の一意性を求める法則 14 本が、経路の段（段 0 = 関係を穴にした骨格、段 1 = 穴に入る関係、段 2 = 法則そのもの）で何を共有するか。(B) 法則の一意性の要請を、法則の構造の事実（`rl_*`）の上に書く 2 案（B1・B2）が、書けるか、何の能力と何本の規則が要るか、直接の判定と同じ組を拾うか。

## 世界の作り方・資料
`sources.lib()` の法則 213 本（`law_rule`）。規則の形は、前提 = `assume`、頭 = `derive` と、関係名に `!` を付けた `require`。`rl_*` は `x.py` の `struct_facts`。案 B1 は、形ごとに 1 本、2 つの法則の `rl_*` が同じなら `dup_law` を導く規則。案 B2 は、形ごとに 1 本、法則に構造の類の個体 `sk(…)` を結ぶ規則（`law_class`、頭に項）と、`one_structure` と同じ形の 1 本（`law_class(a,c) ∧ law_class(b,c) → !same(a,b)`、検出用は `¬same → dup_law`）。

## 規模
一意性を求める法則 14 本（213 本のうち）。法則 213 本の形（前提の数・頭の数・各文の引数の数）は 39 種で、`rl_*` の事実は 1,026。対照は、39 本の写し（C1）と 39 本の構造違いの写し（C2）。

## 語ごとの答え
(A) 一意性を求める法則 14 本。群 = 骨格（`_skeleton(·, {R})`）が同じ法則の群。

| 群 | 法則 |
|---|---|
| 1 | part_antisymmetric, kdep_antisymmetric, kpart_antisymmetric |
| 2 | acyclic, one_name |
| 3 | one_spelling, single, world_unique |
| 4 | one_mod |
| 5 | one_form, unique_in_domain |
| 6 | one_structure |
| 7 | truth_only |
| 8 | collection_level |

| 法則 | 群 | 前提の数 | 変数の数 | 前提の関係 | require の関係 | 能力 |
|---|---|---|---|---|---|---|
| part_antisymmetric | 1 | 2 | 2 | part, part | same | {} |
| acyclic | 2 | 1 | 2 | r_ancestor | same | {} |
| one_spelling | 3 | 2 | 3 | r_written, r_written | same | {} |
| single | 3 | 2 | 3 | r_limit, r_limit | same | {} |
| one_mod | 4 | 4 | 2 | r_same_slot, exists, exists, same | r_mod_differ | {} |
| one_form | 5 | 4 | 4 | form, form, position, position | same | {} |
| one_name | 2 | 1 | 2 | r_pair | r_differ | {} |
| one_structure | 6 | 2 | 3 | sig_class, sig_class | same | {} |
| unique_in_domain | 5 | 4 | 4 | display, display, domain, domain | same | {} |
| truth_only | 7 | 2 | 1 | value, same | same | {} |
| world_unique | 3 | 2 | 3 | presume, presume | same | {} |
| collection_level | 8 | 2 | 2 | of, to | r_ancestor, same | {} |
| kdep_antisymmetric | 1 | 2 | 2 | r_kdep, r_kdep | same | {} |
| kpart_antisymmetric | 1 | 2 | 2 | r_kpart, r_kpart | same | {} |

(B) 法則の側。「組」は、構造が同じ法則の組（`dup_law`）。

| | 規則の本数 | σ_S | 能力 | 組の数 | 直接の判定と同じ集合 | 照合 | 追加 |
|---|---|---|---|---|---|---|---|
| 直接の判定（Python） | 0 | 0 | | 0 | | | |
| 案 B1 | 39 | 532 | {} | 0 | True | 41,776 | 1,026 |
| 案 B2 | 40（形ごと 39 + 一意性 1） | 270 | {c_H} | 0 | True | 22,742 | 1,239 |

対照（213 本に足した 39 本。期待の組の数 = C1 は 39、C2 は 0）:

| 対照 | 期待の組 | 直接の判定 | B1 | B2 | 3 つが同じ集合 |
|---|---|---|---|---|---|
| C1 同じ構造の写し | 39 | 39 | 39 | 39 | True |
| C2 構造が違う写し | 0 | 0 | 0 | 0 | True |

経路の表（段ごとに何が入るか）:

| 種別 | 段 0（骨格） | 段 1（穴に入る観察） | 段 2（法則） | 能力 |
|---|---|---|---|---|
| ノード | `P(x,c) ∧ P(y,c) → !R(x,y)`（`one_structure`） | `sig_class` | `one_structure` | {} |
| 法則（案 B2） | `P(x,c) ∧ P(y,c) → !R(x,y)`（B2 の一意性の 1 本。`one_structure` と骨格が同じ: True） | `law_class`（形ごとの 39 本が導く） | `uniq_law` | {c_H}（観察の導出） |
| 個体（`unique_names`） | 本文が CSCL にない | 本文が CSCL にない | 本文が CSCL にない（`law_given`） | |

## 読めること
- (A) 14 本の骨格は 8 群。同じ骨格の群は、反対称性 3 本、`acyclic`・`one_name`、`one_spelling`・`single`・`world_unique`、`one_form`・`unique_in_domain`。`one_mod`・`one_structure`・`truth_only`・`collection_level` は 1 本ずつ。
- (A) `one_structure` と骨格が同じ法則は、14 本のうち `one_structure` 自身だけ（群の大きさ 1）。案 B2 の一意性の 1 本の骨格は `one_structure` と同じ（[['one_structure']]）。
- (B) 213 本の中に、構造が同じ 2 つの法則は 0 組。対照 C1 は 39 組すべて、C2 は 0 組を、直接の判定・B1・B2 が同じ集合で拾った。
- (B) B1 は 39 本、能力は空集合。B2 は 40 本（形ごと 39 + 一意性 1）、σ_S が B1 の約半分（270 と 532）、能力は c_H（頭に項）。B2 の一意性の 1 本は、ノードの `one_structure` と同じ骨格で、能力は空集合。
- 個体（F の層）の `unique_names` は、本文が CSCL にないので、段 0〜2 を書く材料がなかった。この実験では、個体の側の案を書いていない。

## 限界
- 法則の一意性の要請を書く案が、B1・B2 の 2 つであることが限界であることを #246 で Lean を用いて証明する。
- 一意性を求める法則の選び方が、`require` の関係名による操作的定義であることが限界であることを #246 で Lean を用いて証明する。
- 構造が同じかの判定が、`struct_facts` の事実の一致（構文の一致）であることが限界であることを #246 で Lean を用いて証明する。
- 個体（F の層）の一意性の要請を CSCL の全称法則として書く案が、この実験の対象外であることが限界であることを #246 で Lean を用いて証明する。
- 経路の類似の定義が、骨格（`_skeleton(·, {R})`）の等しさであることが限界であることを #246 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/uniqueness-path`、`experiments/uniqueness_path/`（README.md、run.py、results/cells.json、results/results.md）。
