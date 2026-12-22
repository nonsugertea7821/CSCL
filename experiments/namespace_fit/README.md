# 名前空間の案に、ライブラリの全要素が収まるかの測定（事前登録）

## 調べること
人が渡した名前空間の案（cscl.law.axiom、cscl.law.theorem、cscl.writer、cscl.interpreter、cscl.executor、cscl.evaluator）に、ライブラリの領域（`cscl/library/*`）の要素（概念ノード・個体・事実）が、どれだけ収まるか。収まらない領域があるか。
「収まる」を、次の 2 つの量で測る（閾値は置かない。人が結果を見て決める）。
1. 領域を名前空間に割り当てたとき、割り当て先が無い領域の要素の数と割合。
2. 領域間の依存（`v_use`）を、名前空間の間の辺にしたとき、名前空間の間に循環があるか。

## 世界の作り方・資料
- 資料: `cscl/library/*/*.yaml`（impl/claude-tidy の `8031ba0`）。`ja_dict` は語の辞書なので、要素の数から別に数える。
- 領域の名前空間への割り当て（結果を見る前に置く。名前と、カノンの 3 動詞との対応だけを根拠にした仮置き）:
  - writer（記述）: syntax、ontology、std、signature、ja_basic、en_basic
  - interpreter（解釈）: interp、ja_dict
  - executor（実行）: runtime、exec、exec_world、heartbeat
  - evaluator（評価）: 割り当てる領域なし（評価は Rust・Lean の側にある）
  - law.axiom・law.theorem（法則）: 領域ではなく、領域の中の法則の個体（`law_rule`・`law_given`・`law_relation`）。領域をまたぐ。
  - 名前から決められない領域: norm、obsk、memory、structure（割り当てない。「割り当て先が無い」として数える）。

## 手順
1. 領域ごとに、概念ノード・個体・事実の数と、個体のうち法則（law_rule・law_given・law_relation）の数を数える。
2. 上の割り当てで、名前空間ごとの要素の数、割り当て先が無い領域と要素の数を数える。
3. `v_use` の辺を領域間で集め、名前空間の間の辺の数と、循環の有無を求める。
4. 法則の個体が、名前空間の案のうち、どの領域にどれだけあるか（領域をまたぐ程度）を数える。

## 限界（先に書く）
- 割り当ては、名前と 3 動詞の対応だけに基づく仮置きで、別の割り当ては、この測定の外にある。割り当ての別案との比較が、次の測定になる。
- 公理と定理の区別（証明の有無）は、ライブラリのデータに無く、この測定の対象外。

## 記録の場所
ブランチ `exp/namespace-fit`、ディレクトリ `experiments/namespace_fit/`。
