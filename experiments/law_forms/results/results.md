# 実験 結果: 区別を求める3通りの書き方（same・r_differ・r_mod_differ）の関係（issue #156、サブマイルストーン #153）

判定はしない（人が行う）。案のどれが良いかは、ここでは言わない。事前登録は README（最初の commit）。手順の追加が2つある（下の「手順の変更」）。

## 調べたこと
区別を求める3通りの書き方（求める文が `same`、`r_differ`、`r_mod_differ`）が、同じ形の別の書き方か。(A) 3通りを、領域の関係 E と観察する関数 f の鍵の制約に揃え、Lean で関係を証明した。(B) `one_name` の領域 `r_pair` を外したとき、ライブラリの実データで何が起きるかを数えた。(C) 12 件の法則の前提を並べた。

## 世界の作り方・資料
- (A) `Statements.lean`・`Proofs.lean`（`sorry` なし）。鍵の制約 KeyP(E, f): E で結ばれる、名前が違う2つは f の値が違う。同一の制約 KeyS(E): E で結ばれる2つは同じ。差の関係 differ: 集合値の関数 g について、lacks（相手が持ち自分が持たない要素がある）のどちらかの向き。
- (B) `cscl/` の複製（main、`cscl.yaml`）に、探りの法則を足して型検査した。探りの法則: `probe_one_name_all`（異なる全ての組が `r_differ`）、`probe_pair_count`（`r_pair` の組を違反で数える）、`probe_all_differ`（`r_pair` を前提にしない `lacks` から導いた差の関係で、異なる全ての組が差を持つか）、`probe_noacc_pair`（積み上がった式 `r_acc` を持たない異なる2つの組を違反で数える）。
- (C) 検査器が読む法則 `O["laws"]`（main、218 件）のうち、求める文が肯定の `same`（導く文がない）、`r_differ`、`r_mod_differ` の法則。

## 規模
(A) 命題 7。(B) 存在する語 n = 281、異なる全ての順序つきの組 n(n−1) = 78,680。(C) 法則 12 件。小さい。

## 語ごとの答え
### (A) Lean（命題の内容と、依存する公理）
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `keyP_iff_keyS` | KeyP(E, f) と KeyS(E ∧ f の値が同じ) は同値 | `propext`・`Classical.choice`・`Quot.sound` |
| `keyS_iff_keyP_const` | KeyS(E) と、f が定数の KeyP(E, f) は同値 | 同上 |
| `differ_iff_ne` | differ(g)(u, v) と g u ≠ g v は同値 | 同上 |
| `keyP_iff_differ` | 集合値の関数 g の KeyP(E, g) と、E で結ばれる異なる2つが differ を持つことは同値 | 同上 |
| `slot_iff_joint` | s の値が同じ組で f が違うことは、(s, f) の組で全ての組を区別することと同値 | なし |
| `keyP_mono` | E を狭めると、KeyP は弱くなる | なし |
| `restriction_strict` | 狭めた E' の KeyP が成り立ち、E の KeyP が成り立たない例がある（要素 3、f は 0↦0、1↦1、2↦1） | `propext` |

### (B) ライブラリの実データ（違反の数。1つの組は、順序つきの2通りを別に数える）
| 探りの法則 | 違反の数 |
|---|---|
| `probe_pair_count`（`r_pair` の組） | 5,698 |
| `probe_one_name_all`（異なる全ての組のうち `r_differ` が成り立たない） | 72,982 |
| `probe_all_differ`（`r_pair` を前提にしない差の関係が成り立たない異なる組） | 3,366 |
| `probe_noacc_pair`（積み上がった式を持たない異なる2つ） | 2,162（= 47 × 46。該当する語 47） |

- 5,698 + 72,982 = 78,680 = n(n−1)。`one_name` の違反は 0（既存の検査）。
- `probe_all_differ` の 3,366 件のうち、積み上がった式を持たない 47 語どうしの組が 2,162、残りが 1,204（順序つき。602 組）。3,366 件すべてが `r_pair` の外。

### (C) 12 件の前提と求める文
| 法則 | 求める文の関係 | 前提 | 求める文 |
|---|---|---|---|
| `part_antisymmetric` | `same` | part(var1, var2) ∧ part(var2, var1) | same(var1, var2) |
| `one_spelling` | `same` | r_written(var1, var2) ∧ r_written(var1, var3) | same(var2, var3) |
| `single` | `same` | r_limit(var1, var2) ∧ r_limit(var1, var3) | same(var2, var3) |
| `one_mod` | `r_mod_differ` | r_same_slot(var1, var2) ∧ exists(var1) ∧ exists(var2) ∧ ¬same(var1, var2) | r_mod_differ(var1, var2) |
| `one_form` | `same` | form(var1, var3) ∧ form(var2, var3) ∧ position(var1, var4) ∧ position(var2, var4) | same(var1, var2) |
| `one_name` | `r_differ` | r_pair(var1, var2) | r_differ(var1, var2) |
| `one_structure` | `same` | sig_class(var1, var3) ∧ sig_class(var2, var3) | same(var1, var2) |
| `unique_in_domain` | `same` | display(var1, var3) ∧ display(var2, var3) ∧ domain(var1, var4) ∧ domain(var2, var4) | same(var1, var2) |
| `truth_only` | `same` | value(truth, var1) ∧ ¬same(var1, true) | same(var1, false) |
| `world_unique` | `same` | presume(var1, var2) ∧ presume(var1, var3) | same(var2, var3) |
| `kdep_antisymmetric` | `same` | r_kdep(var1, var2) ∧ r_kdep(var2, var1) | same(var1, var2) |
| `kpart_antisymmetric` | `same` | r_kpart(var1, var2) ∧ r_kpart(var2, var1) | same(var1, var2) |

## 読めること
- (A) 鍵の制約 KeyP と同一の制約 KeyS は、互いに書き換えられる。求める文が `same` の書き方は、f を定数にした KeyP、`r_differ` の書き方は、集合値の関数 g の KeyP。同じ位置の限定（`one_mod` の前提 `r_same_slot`）で区別することは、位置との組で区別することと同値。
- (A) 3通りは、領域 E と観察する関数 f が違う。E を狭めると制約は弱くなり、制約が成り立つのに、狭める前の制約が成り立たない例がある。
- (B) `r_differ` は、`lacks`（前提に `r_pair` を持つ）から導かれ、`r_pair` の外の組では、どの組にも成り立たない（`probe_one_name_all` の違反が、`r_pair` の外の組の数と同じ）。`r_pair` は、異なる全ての順序つきの組の 7.2%（5,698 / 78,680）。
- (B) `r_pair` を外した差の関係では、式の集合が互いに含み合う異なる組が 3,366 ある（積み上がった式を持たない 47 語どうしが 2,162、それ以外が 1,204）。これらの組が、区別する公理として違反かどうかは、この実験の範囲で決まらない。
- (C) 求める文が `same` の 10 件の前提は、次の形に分かれる。値の関係を2つの個体に当てて同じ値を求める形（`one_structure`・`one_form`・`unique_in_domain`）、1つの個体に2つの値を結ぶ形（`one_spelling`・`single`・`world_unique`）、2つの個体の間の関係が両向きに成り立つ形（`part_antisymmetric`・`kdep_antisymmetric`・`kpart_antisymmetric`）、否定を含む形（`truth_only`）。`one_name` の前提は `r_pair` のみ。`one_mod` の前提は `r_same_slot` と存在と同じでないこと。

## 限界
- 領域の広げ方が、one_name の前提 r_pair を外した1通りであることが限界であることを #171 で Lean を用いて証明した。
- 命題が、領域 E と観察する関数 f を型の変数に抽象したものの上にあることが限界であることを #172 で Lean を用いて証明した。
- 一意性制約・関数従属・反対称性への読み分けが、前提の文を人が読んだ結果であることが限界であることを #152 で Lean を用いて証明する。

## 手順の変更（結果を見たあとで変えたもの。元の手順と結果は残してある）
1. 手順 B の探りを2回足した。1回目（`summary_b_first.json`）の `probe_one_name_all` は、`r_differ` が `r_pair` の外で導かれないため、式の集合が同じ組を測れていなかった。そこで `probe_all_differ`（`r_pair` を前提にしない `lacks`）を足した（`summary_b_second.json`）。その 3,366 件の内訳のために、`probe_noacc_pair` を足した（`summary_b.json`）。
2. 手順 C の絞り込みを、求める文が肯定の `same` に直した。1回目（`summary_c_first.json`）は、求める文が否定の `same`（`acyclic`・`collection_level`）も入って 14 件だった。

## 記録の場所
ブランチ `exp/law-forms`、ディレクトリ `experiments/law_forms/`（README、`Statements.lean`・`Proofs.lean`、`run_b.py`・`run_c.py`、`results/summary_*.json`、この `results.md`）。
