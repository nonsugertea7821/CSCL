# 実験 結果: 法則の地位（公理・定義・定理）と Lean の宣言の種類の対応（issue #163、サブマイルストーン #153）

判定はしない（人が行う）。案のどれが良いかは、ここでは言わない。事前登録は README（最初の commit）。手順の追加が2つある（下の「手順の変更」）。
文中の `laws` は、この実験を走らせた時点の main の名前（法則の最上位概念）。PR #158 で `axiom` に付け替えている。

## 調べたこと
(A) 地位の概念（公理の法則・定理の法則）を `extends` で足したとき、検査器と `is_a` が何を言うか。内容（区別する）と地位の両方を持つ概念を書けるか。(B) 今の 218 件の法則を、求める文の有無で分け、求める文がある規則が、他の法則から導けるか。(C) #146 で Lean が証明した 10 命題の依存する公理が、CSCL に置かれているか。(D) 「公理の下位の概念の個体は、定理の概念の個体でない」を Lean で証明できるか。

## 世界の作り方・資料
- (A) #154 の検査器の変更（2か所）を当てた複製の中で、`law_rule` の下位に `axiom_law`・`theorem_law`、`axiom_law` の下位に `distinguishing_axiom_law`（求める文を `same_sentence` で限定）を足した。変種: S0（地位の概念に式なし）、S1（地位を、足した動詞 `v_follow`（他の法則から導かれる）で限定。`axiom_law` は `v_follow` の否定、`theorem_law` は `v_follow`）。内容と地位の両方を持つ概念 `distinguishing_theorem_law` の書き方: P1（`extends` を2つ並べる）、P2（`theorem_law` の下位に、内容の限定を重ねて書く）、P3（`distinguishing_law` の下位に、`is` で `theorem_law` を限定する。P1 の結果を見て足した）。個体 `dax_ks_u`（種類 `distinguishing_axiom_law`）は #146 の LB と同じ規則。世界は W0・W1（#146）。
- (B) 検査器が読む法則 `O["laws"]`（main、218 件）。「他の法則から導ける」の定義は README。
- (C)(D) #146 の `Proofs.lean`（`exp/ax-distinction-axiom`）、本実験の `Proofs.lean`。

## 規模
(A) 12 変種（S0・S1 のそれぞれ、W0・個体つき W0・個体つき W1・P1・P2・P3）。(B) 求める文がある規則 54 件、規則として使える法則 156 件。(C) 命題 10。(D) 命題 3。小さい。

## 語ごとの答え
### (A) 検査器
| 変種 | W0 の誤り | 内訳（法則名つき） |
|---|---|---|
| S0 | 8 | 「式がない」2、`monotone` 2、`one_name` 2、`one_structure` 2（`axiom_law` と `theorem_law` が、式がなく、構造が同じ） |
| S1 | 0 | |
| S1 + 個体 `dax_ks_u` | W0: 0、W1: 2 | W1 の 2 は `dax_ks_u`（#146 の LB と同じ） |
| S1 + P1 | 5 | 「`extends` は並べない。AND は「属する」（`is`）で限定して書く」、「式がない」、`monotone` 1、`named_mod_share` 2 |
| S1 + P2 | 2 | `named_mod_share` 2（`distinguishing_axiom_law` と `distinguishing_theorem_law` が、同じ中身 `{of: [v_require, from], with: same_sentence}` を足す） |
| S1 + P3 | 3 | `mod_fits_to` 1（`of: [is, to]` で限定した上位 `theorem_law` が、`is` の終点の種類 `kind` と重ならない）、`named_mod_share` 2 |
| S0 + P1 / P2 / P3 | 16 / 12 / 14 | S0 の誤りに、上と同じ種類の誤りが加わる |

`is_a`（検査器、S1。S0 も同じ）:
| 組 | 真偽 |
|---|---|
| `distinguishing_axiom_law` < `axiom_law` | 真 |
| `distinguishing_axiom_law` < `law_rule` | 真 |
| `distinguishing_axiom_law` < `theorem_law` | 偽 |
| `axiom_law` < `theorem_law` | 偽 |
| P2: `distinguishing_theorem_law` < `theorem_law` | 真（< `axiom_law`、< `distinguishing_axiom_law` は偽） |
| P3: `distinguishing_theorem_law` < `distinguishing_law`・< `law_rule` | 真（< `theorem_law` は偽） |

### (B) 地位の census と導けるか
| 分類 | 件数 |
|---|---|
| 導くだけの規則（求める文がない） | 159 |
| 求める文がある規則 | 54 |
| `law_given` | 5 |

求める文がある規則 54 件の結果:
| 結果 | 件数 |
|---|---|
| 他の法則から導けた | 0 |
| 導けなかった | 35 |
| 前提に否定・個数を持つ（検査の対象外） | 10 |
| 求める文に否定を持つ（検査の対象外） | 9 |

対照（導けなかった 35 件それぞれに、その法則の複製（変数名を付け替えたもの）を規則に加えて、同じ検査をした）: 35 件すべてが導けた。

### (C) Lean が依存する公理（#146 の 10 命題、`#print axioms`）
| 依存する公理 | 命題 |
|---|---|
| なし | `nested_iff_joint`、`pound_passes`、`days_hours_distinct`、`undeclared_alias_passes` |
| `propext` | `twinS_mono`、`dax_mono_basis`、`dax_mono_domain`、`twinS_refs_iff_twin`、`alias_caught` |
| `propext`、`Classical.choice`、`Quot.sound` | `one_structure_is_dax` |

CSCL（`cscl/`・`docs/`）で `propext`・`Classical.choice`・`Quot.sound`・`sorryAx`・`Lean.ofReduceBool` を文字列検索した一致の数は、すべて 0。

### (D) 本実験の Lean（`Proofs.lean`、`sorry` なし）
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `sub_of_axiom_is_axiom` | 公理の概念と定理の概念の個体が重ならないとき、公理の概念の下位の概念の個体は、定理の概念の個体でない | なし |
| `axiom_concept_not_below_theorem` | 定理の概念が個体を持つなら、定理の概念は公理の概念の下位でない | なし |
| `neutral_top_model` | 地位に中立な最上位の下に、公理・定理の概念を置き、個体が重ならない階層がある（概念 3、個体 3） | `propext` |

## 読めること
- (A) 地位の概念を式なしで足すと（S0）、`monotone`・`one_name`・`one_structure` が止める。`v_follow` で限定すると（S1）、誤り 0 で、個体も法則として読まれ、#146 の LB と同じ違反を出した。
- (A) `axiom_law` と `theorem_law` は、`is_a` で互いの下位でない。`distinguishing_axiom_law` は `axiom_law` と `law_rule` の下位で、`theorem_law` の下位でない。公理の下位の概念は、定理の下位にならない（(D) の命題と同じ向き）。
- (A) 内容と地位の両方を持つ概念は、`extends` を2つ並べる形（P1）を、検査器が言葉で止めた。地位ごとに内容の概念を別に足す形（P2）は、`is_a` が通ったが、内容の同じ限定を2つのノードが足すので `named_mod_share` が止めた。`is` で限定する形（P3）は、`distinguishing_theorem_law` が `theorem_law` の下位にならなかった。
- (B) 求める文がある規則 35 件は、他の法則から導けなかった。対照は、検査の計算が動いていることを示す。対象外の 19 件は、検査していない。導くだけの規則 159 件と `law_given` 5 件は、この検査にかけていない。
- (C) 依存する公理が CSCL に置かれている数は 0。10 命題のうち 4 は、公理に依存しない。
- (D) 3 命題が通った。2 つは公理に依存しない。

## 限界
- 他の法則から導けるかの検査の範囲が、前向きの不動点計算（Horn 規則と等号の 156 規則）であることが限界であることを #164 で Lean を用いて証明した。
- 法則の地位の分類の基準が、求める文の有無であることが限界であることを #165 で Lean を用いて証明した。
- 地位を表す概念の式が、足した動詞 v_follow 1つ（他の法則から導かれる）であることが限界であることを #166 で Lean を用いて証明した。
- Lean の公理が CSCL に置かれているかの判定が、名前の文字列の一致であることが限界であることを #167 で Lean を用いて証明した。
- 手順 D の命題が、概念を述語の集合に抽象したものの上にあることが限界であることを #168 で Lean を用いて証明した。

## 手順の変更（結果を見たあとで変えたもの。元の手順と結果は残してある）
1. 手順 B に、確認用の対照を足した（導けた法則が 0 件だったため、検査の計算が動いているかを、各法則の複製を規則に加えて確かめた。README の手順にない）。
2. 手順 A に P3 を足した（P1 の結果で、検査器が「AND は「属する」（`is`）で限定して書く」と言ったため。1回目の結果は `summary_a_first.json`）。
3. 手順 C は、README の「CSCL のノード・個体・法則に置かれているか」を、`cscl/`・`docs/` の文字列検索で行った。

## 記録の場所
ブランチ `exp/law-status`、ディレクトリ `experiments/law_status/`（README、`Statements.lean`・`Proofs.lean`、`run_a.py`・`run_b.py`・`run_c.sh`、`lib.py`・`daxlib.py`・`patch.py`、`results/summary_*.json`、`results/axioms_146.txt`、この `results.md`）。
