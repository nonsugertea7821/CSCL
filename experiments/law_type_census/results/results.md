# 実験 結果: 法則（law_rule）の型の census（issue #150、サブマイルストーン #49）

判定はしない（人が行う）。事前登録は README（最初の commit）。手順の追加が1つある（下の「手順の追加」）。

## 調べたこと
現在の体系の `law_rule` 全部について、(1) 求める文の形、(2) `same` を求める法則の前提の形、(3) 法則の概念が分化しているか（文法の法則の種類と、`law_rule` の下位の概念の数）を数えた。人の見立て（#146 の結果を受けて）: 今の公理は適切に定義されていない、または分化していない可能性がある。

## 世界の作り方・資料
`type_checker.build()` が返す体系 `T.O['laws']`（`cscl.yaml` の範囲）。全 218 件のうち `law_rule` が 213 件（残り 5 件は `law_given`）。分類は `count.py`（結果は `results/summary.json`）。

## 規模
`law_rule` 213 件。小さい母集団。

## 語ごとの答え
### (1) 求める文の形（213 件）
| 型 | 件数 | 内容 |
|---|---|---|
| (a) `same`（肯定）を求める | 10 | 名前の一致を求める。9 件は前提の文を入れ替えても集合が変わらない（対称）、1 件（`truth_only`）は対称でない |
| (b) `r_differ` を求める | 1 | `one_name` |
| (c) 導く文だけ | 159 | 求める文がなく、関係を導く |
| (d) それ以外の求める文 | 43 | `monotone`、`at_axis`、`one_mod`、`layered` など |

(d) の求める文には、導いた関係 `r_mod_differ` を求める `one_mod` が含まれる。`same` の否定（`neg`）を求める文は、`truth_only` の前提にだけある。

### (2) `same` を求める 10 件の前提の形
前提の文の形（`R` は関係、`x`・`y` は名前が一致するか問う2つ、`z`・`w` は共通の変数）で並べた。

| 前提の形 | 法則 | 前提の関係 |
|---|---|---|
| R(x, z) と R(y, z) から x = y（相手が同じなら同じ） | `one_structure` | `sig_class` |
| 同上。2つの関係を並べる | `one_form` | `form`、`position` |
| 同上。2つの関係を並べる | `unique_in_domain` | `display`、`domain` |
| R(z, x) と R(z, y) から x = y（始点が同じなら終点は同じ） | `one_spelling` | `r_written` |
| 同上 | `single` | `r_limit` |
| 同上 | `world_unique` | `presume` |
| R(x, y) と R(y, x) から x = y（互いに R なら同じ） | `part_antisymmetric` | `part` |
| 同上 | `kdep_antisymmetric` | `r_kdep` |
| 同上 | `kpart_antisymmetric` | `r_kpart` |
| `value(truth, x)` と `same` の否定から x = false | `truth_only` | `value`、`same` |

前提の形の読み分けは、前提の文を人が読んだ結果（`count.py` が出すのは対称かどうかまで）。

### (3) 概念の分化
- 文法の法則の種類（`grammar.laws`）: `law_rule`、`law_given` の 2 つ。
- `law_rule` の下位の概念: 0 個。213 件はすべて `law_rule` の個体として、直接並ぶ。
- 前提が同じ形の法則（例: 上の表の相手が同じなら同じ、の 3 件）の間に、共通の上位の概念はない。

## 読めること
- `same` を求める法則 10 件のうち 9 件は、3 つの型（相手が同じなら同じ 3 件、始点が同じなら終点は同じ 3 件、互いに R なら同じ 3 件）のどれかの形をしている。3 つの型は、データベースの用語では、それぞれ、一意性制約（キー）、関数従属、反対称性の形に当たる。
- 「相手が同じなら同じ」の 3 件（`one_structure`・`one_form`・`unique_in_domain`）は、領域 A の名前が違う 2 つは根拠 Σ で区別できる、という型 D(A, Σ)（#146）の特別な場合。Σ は `{sig_class}`、`{form, position}`、`{display, domain}`、領域は全ノード、動詞の位置の使用、領域の中の概念。
- 区別を求める主張は、少なくとも 3 つの書き方で現れる: `same` を求める（10 件）、`r_differ` を求める（`one_name`）、導いた関係 `r_mod_differ` を求める（`one_mod`）。
- 法則の型の名前も、型どうしの上下の関係も、体系には書かれていない。`extends` と `mod` で分化させた形（#146 の LD・LD2）は、この体系の `law_rule` が下位の概念を持たない形（`grammar.laws` が `law_given`・`law_rule` の 2 つ）と、`law_rule` がすでに `mod: {of: [v_assume, from], with: premise}` を持つこと（`named_mod_share`、`monotone`）で止まった。

## 限界
- 型の分類の基準が、規則の前提と求める文の書き方であること（法則の意味の分類の外）が限界であることを #151 で Lean を用いて証明した。
- 一意性制約・関数従属・反対称性への読み分けが、前提の文を人が読んだ結果であることが限界であることを #152 で Lean を用いて証明した。

## 手順の追加（結果を見たあとで足したもの）
README の手順は、対称かどうかの判定までだった。結果を見て、10 件の前提の文を出力し、人が読んで、3 つの型（一意性制約・関数従属・反対称性）に読み分けた。元の手順と結果は変えていない。

## 記録の場所
ブランチ `exp/law-type-census`、`experiments/law_type_census/`（README、count.py、results/）。
