# 実験AX 結果: 軸と kind の関係・換算の関係を、既存の構文で事実として書けるか（issue #50）

判定はしない（人が行う）。事前登録は README（commit f1d940c）。手順の変更が1つある（下の「手順の変更」）。

## 調べたこと
軸と kind の関係（yen → money など）と、換算の関係（dollar と yen の間の比 150 など）を、既存の構文（`nodes`・`individuals`・`facts`）だけで書けるか。検査器が受け付けるか。書いた事実が、構造の類（`sig_classes`）の計算に入るか。

## 手順の変更（理由つき。元は残す）
初回（`run_first.py`、`results/summary_first.json`）で、私が定義した kind のノード `quantity_kind`（`mod: {of: [v_level, from]}`）が、法則 `named_mod_use`（名前のある中身は名前で書く）に違反し、個体の変種すべてに1件ずつ混ざった。README の限界に書いた事態。kind と換算の比の個体を、既存のノード `magnitude` の個体（`{is: magnitude}`）にして、新しいノードを定義しない形に直して再実行した（`run.py`）。初回の他の結果は、定義の誤りの1件を除いて、同じ傾向（B0 は同じ。kind の変種は、個体で1件、ノード・axes で3件に対し、再実行で個体 0、ノード・axes で 2 件）。

## 世界の作り方・資料
README のとおり。軸の要素の形 3（`axes` 節、ノード、個体）、軸 8、kind 5、換算 3。既存の動詞 7（kind）と 3（換算）。検査器は `type_checker.build()`。

## 規模
変種 36（B0 3、kind 21、conv 12）。各変種で検査器を1回走らせた。

## 語ごとの答え
### B0（事実なし、軸の要素の定義だけ）
| 形 | 検査 | 誤り | 内訳 |
|---|---|---|---|
| axes（`axes:` 節の8軸） | 通る | 0 | |
| node（`extends: axis`、`mod: v_compose to number`） | 落ちる | 224 | one_name 56、one_structure 56、specific 56、named_mod_share 56（8軸が1つの類） |
| individual（`{is: axis}`） | 通る | 0 | 8個の個体は定義が同じ（`display` だけが違う）。重複としては検出されない |

### kind（軸と kind の関係。各軸に `{is: 動詞, from: 軸の要素, to: k_<kind>}`）
B0 との差（新しく出た誤り）と、検査:

| 形 | v_refer、v_depend、v_compose、v_measure、v_express、v_level | v_involve |
|---|---|---|
| axes | 落ちる。新しい誤り 2（`k_money`・`k_duration` に「関係 continuant の事実が2つ以上ある」） | 同じ（2） |
| node | 落ちる。新しい誤り 2（同上）。B0 の 224 は残る | 同じ（2） |
| individual | 通る。誤り 0 | 落ちる。誤り 8（from の軸の個体が、動詞のその位置（occurrent）を占められない） |

書いた事実の行数（`syntax_facts` に、軸・kind・換算の個体を含む行）: individual の kind 変種で 47（v_involve は 42）、node と axes で 18。
構造の類が同じになる軸のノード: node 形で、B0 も kind 変種も、8軸が1つの類（事実を足しても変わらない）。個体は `sig_classes` の対象ではない。

### conv（換算の関係。kind は `v_refer`）
| 形 | 書き方 | 動詞 v_depend、v_express、v_compose |
|---|---|---|
| node | direct（軸の要素どうし） | 落ちる。新しい誤り 2（kind と同じ） |
| node | via（比の個体 `conv_a_b: {is: magnitude, val: {amount: 比}}` を間に置く） | 落ちる。新しい誤り 5（`k_money`・`k_duration`・`conv_dollar_yen`・`conv_euro_yen`・`conv_days_hours` に、同じ誤り） |
| individual | direct | 通る。誤り 0（事実の行 55） |
| individual | via（`val: {amount: 150}` など） | 通る。誤り 0（事実の行 70） |

## 読めること
- 軸を個体にすると、軸と kind の関係は、既存の動詞（6つ）の事実として、検査を通って書ける。換算の関係も、軸の要素どうしの事実（比なし）と、比の個体を間に置く形（比は個体の `val` の `amount`）で、通って書ける。
- 軸をノードにすると、同じ事実は、kind の個体に複数の事実が集まる形（`k_money` に yen・dollar・euro の3つ）が、「関係 continuant の事実が2つ以上ある」に当たる。この誤りは、軸の要素がノードのとき（kind レベルの文として読まれるとき）に出た。`axes` 節の軸の名前を `from` に書いても、同じ誤りが出た（軸の名前が、個体でもノードでもないため、始点として読まれず、`to` の個体についての事実と読まれたと推測するが、確かめていない）。
- 事実は、ノードの構造の類を変えない。ノードの形の軸8つは、事実を足しても1つの類のまま（重複の誤りは、事実では解消しない）。軸と kind の関係を、ノードの式（`mod`）に書く形は、この実験では測っていない（実験AI の I5・I6）。
- 個体の形は、定義が同じ個体が8つあっても、検査が通る（重複を検出する法則がない）。軸と kind の関係の事実を足しても、個体どうしの区別が検査されることはない。
- `v_involve`（位置の型が occurrent）は、軸の個体（continuant）を from に置けない。動詞の位置の型は、検査される。

## 限界
- 動詞は、既存の動詞のうち7つ。通ったことは、その動詞が「kind を持つ」意味になることを示さない。意味は見ていない。
- kind と換算の比の個体を、`magnitude` の個体にした。別のノードの個体にしたときは測っていない。
- 個体に集まる事実が1つだけという制約（「関係 continuant の事実が2つ以上ある」の読み）の意味を、検査器の本体では確かめていない。
- 軸の要素ごとに、1つの値の事実だけを置いた。1つの軸が複数の kind を持つ場合などは、測っていない。
- 検査が通ることと、どの法則も軸の事実を読まないこと（受理の規則に使われないこと）は別。法則は、まだこれらの事実を読まない。

## 記録の場所
ブランチ `exp/ax-kind-in-language`、`experiments/ax_kind_in_language/`（README、run.py、run_first.py、results/）。
