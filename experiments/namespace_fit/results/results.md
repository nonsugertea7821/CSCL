# 名前空間の案への収まり（結果）

## 調べたこと
人が渡した名前空間の案（cscl.law.axiom、cscl.law.theorem、cscl.writer、cscl.interpreter、cscl.executor、cscl.evaluator）に、ライブラリの領域の要素が、どれだけ収まるか。
領域を割り当てたときの、割り当て先が無い領域の要素の数と、名前空間の間の `v_use` の辺に循環があるかで測った。

## 世界の作り方・資料
- 資料: `cscl/library/*/*.yaml` の 16 領域（impl/claude-tidy の `8031ba0`）。
- 割り当て: README に結果を見る前に置いた仮置き（writer = syntax・ontology・std・signature・ja_basic・en_basic、interpreter = interp・ja_dict、executor = runtime・exec・exec_world・heartbeat）。evaluator に割り当てる領域は 0。

## 規模
要素（概念ノード + 個体 + 事実）は全体で 6648。辞書 `ja_dict` の 1809 を除くと 4839。法則の個体（law_rule・law_given・law_relation）は 906。

## 語ごとの答え
表の数は、要素（ノード + 個体 + 事実）の数。割合は、全体 6648 に対する値。括弧内は ja_dict を除いた 4839 に対する値。

| 名前空間 | 領域 | 要素 | 割合 |
|---|---|---|---|
| writer | syntax・ontology・std・signature・ja_basic・en_basic | 1375 | 20.7%（28.4%） |
| interpreter | interp・ja_dict | 1864（ja_dict を除くと 55） | 28.0%（1.1%） |
| executor | runtime・exec・exec_world・heartbeat | 275 | 4.1%（5.7%） |
| evaluator | 割り当てた領域なし | 0 | 0% |
| 割り当て先が無い領域 | memory・norm・obsk・structure | 3134 | 47.1%（64.8%） |

割り当て先が無い領域の内訳は、structure 1926（ja_dict を除いた全体の 39.8%）、memory 745、norm 434、obsk 29。

法則の個体の領域別の数: structure 388、syntax 252、norm 148、std 38、exec 28、interp 18、obsk 9、ontology 8、memory 7、runtime 5、heartbeat 3、ja_dict 2。領域の割り当て先で束ねると、writer 298、executor 36、interpreter 20、割り当て先が無い領域 543（全体の 906 に対し 59.9%）。

名前空間の間の `v_use` の辺（from → to: 数）: executor → executor 5、executor → writer 4、executor → 割り当て先なし 1（heartbeat → memory）、interpreter → writer 6、interpreter → executor 1（ja_dict → runtime）、interpreter → interpreter 1、writer → writer 7、割り当て先なし → writer 6、割り当て先なし → interpreter 2。
名前空間の間には循環が 1 つあった: executor → 割り当て先なし → interpreter → executor（heartbeat → memory、memory → interp、ja_dict → runtime の 3 辺が作る）。領域の間（16 領域）に循環は 0。

## 読めること
- 数: 仮置きの割り当てで、割り当て先が無い領域の要素が 47.1% を占めた。辞書を除くと 64.8%。最大は structure（1926）。
- 数: 法則の個体の 59.9%（543/906）が、割り当て先が無い領域にある。法則は領域の中にあり、cscl.law.axiom・cscl.law.theorem の下に収めるには、領域をまたいで法則を集める必要がある。
- 数: 名前空間の間の循環は、領域の間の循環が 0 のところに、領域を束ねたことで生じた。循環を作る 3 辺のうち 2 辺（heartbeat → memory、ja_dict → runtime）は、領域を別の名前空間に割り当てれば解ける辺。
- 私の読み: 案は、目的の 3 動詞（記述・解釈・実行）に対応する領域（syntax、interp、runtime・exec）に収まる。規範（norm・obsk）、記憶（memory）、構造（structure）に対応する名前空間の数は 0。ADR 0017 の 3 つの柱のうち、案に含まれる柱は目的の 1 つで、規範と記憶に当たる名前空間は、案の外にある。
- 弱い根拠: 割り当ては、名前と 3 動詞の対応だけで置いた 1 通り。

## 限界
- 領域の割り当ての案の数が 1 であることが限界であることを node:mem_o_ns_assign で Lean を用いて証明する。
- 公理と定理を区別するデータ（証明の有無を持つ法則の数）が 0 であることが限界であることを node:mem_o_ns_axiom で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/namespace-fit`、ディレクトリ `experiments/namespace_fit/`（`README.md` が事前登録、`measure.py` が測定、`results/raw.txt` が生の出力）。
