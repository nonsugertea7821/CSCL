# 実験F: 法則の3軸の分類（一度目）

探索的な分類。基準を、表を作る前にここに固定する。判定（分類が妥当か）は人が行う。
用語: 公理は信頼する前提、定理は公理から導かれるもの。いまは、どの法則も他から導いていないので、218件（law_rule 213、law_given 5）はすべて公理である。

## 軸2: 規則としての役割（法則の書式から機械的に決める）
- 定義の規則（Datalog の規則）: `v_derive` だけを持つ。
- 整合性制約: `v_require` を持つ。
- 検査器が与える意味: `law_given`。

## 軸1: 何について述べるか（使う関係から機械的に決める）
記法の世界の事実（型検査器の `syntax_facts()`）で、各関係の引数に入る要素の種類を数えた（README の下の表）。その観察をもとに、入力の関係（どの法則も導かない関係）を次の区分に当てる。この対応表は私の判断で、ここに固定する。

| 区分 | 入力の関係 |
|---|---|
| 字句（表示語と綴り） | display、r_written |
| 個体の事実（ABox の行） | fact_verb、fact_from、fact_to、is |
| 概念（TBox） | extends、from、to、new_kind、form、sig_class |
| 式（構文） | mod、mod_by_name、mod_content、of、with、position、neg、at、quant、val、cmp、holds、pre、part_of_verb、part_from、part_to、assume_neg、refer |
| 軸（値の型） | axis、value |
| モジュール（領域・層） | domain、law_domain、v_use、presume |
| 存在 | exists |
| 基礎の関係（個体の関係） | same、above、part、after、depend、involve（法則の中で入力として使われるとき） |

導かれる関係（`v_derive` の結論に出る関係）の区分は、それを導く規則の前提に出る関係の区分の和とし、繰り返し広げて決める。
法則の区分は、その法則が使う関係の区分の和とする。
例外: 使う関係がすべて基礎の関係の法則（10件）は、「基礎の関係（記法の世界と実行の世界の両方）」とする。law_given は「実行」とする。

## 軸3: 依拠する理論
- 基礎の関係だけの法則（10件）は、式の形で決める: 推移性・非対称性・反対称性は、part なら部分全体論、after・above なら順序の理論。存在と同一性の法則は自由論理。存在の伝播（exists(a) ∧ R(a,b) → exists(b)）は依存の理論。
- それ以外は、法則の名前の手がかりで、仮に当てる（名前による仮の分類と明記する）。手がかりの表:

| 名前の手がかり | 理論 |
|---|---|
| kpart_ | 部分全体論（種類の層） |
| kdep_ | 存在論的依存の理論（種類の層） |
| closed_、op_、in_op | 普遍代数（演算について閉じた集合） |
| narrow_ | 部分型と変性 |
| above_、acyclic、ancestor | 順序の理論 |
| one_、unique | 一意性（同一性・一意名） |
| truth、world | 真理述語・可能世界 |
| layered、visible、use_ | モジュール（名前の可視性） |
| law_given の unique_names | 一意名仮説（UNA） |
| law_given の frame | フレーム公理 |
| law_given の step、halt | 操作的意味論 |
| law_given の no_confusion | 一意名仮説（UNA）の一種と仮に置く |

- どれにも当たらないものは「未分類（要確認）」とする。未分類は、既知の理論に当たらないのか、私の手がかりが足りないのかを、人が見て決める。

## 出力
`results/results.md`: 218件の表（名前、領域、軸2、軸1、軸3、式）と、軸ごとの件数。
