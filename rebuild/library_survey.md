# 今の語彙を核で書く測定

対象は `cscl/library/*/*.yaml` の概念ノード 277 個。`cscl/toolchain/memory/memory.yaml` の 38 個を足した 315 個の値は、最後の節に置く。
数は `cscl core-survey`（全件の試行は `--every`、315 個は `--all`、Lean の書き出しは `--lean`）が出す。

読み方は 2 つ。
- 厳しい読み: 核の外の書き方を持つノードを、名前だけの原子とする。
- 緩い読み: 核の外の書き方だけを落とし、残りを核の項とする。

`form: [動詞, 位置]` は、型検査器と同じく、その位置の種類を上位とし、その位置に立つことを種差とする。`any` は `top`。
ノードに直接書いた `of` は、型検査器が `mod` に展開する形と同じ種差として読む。

## 1. 書き方

| 分け方 | 数 |
|---|---|
| extends と mod（of・with・neg）だけ | 80 |
| 略記で書かれ、展開すると核に入る（form 31、名前付きの mod と直接の of 78） | 109 |
| 核の外の書き方を持つ | 87 |
| `any`（top） | 1 |

核の外の 87 個の内訳（重なりあり、`any` を除く）: from/to 53、holds 31、pre 13、post 13、at 13、new_kind 10、verbatim 8、many 7、val 3、位置 new 2、always・sometime・quant・cmp 各 1。
- from/to を持つ 53 個は、動詞の全部（v_* 42 個、j_* 8 個、p、is、system_act）。
- at の 13 個のうち generically_dependent_continuant・steps・some の 3 個は `count: {ge: 1}` で、核の「ある」と同じ意味になる。
- many だけの 6 個と verbatim だけの 6 個は、印を外せば核に入る。
- form の 31 個の上位は、動詞の from/to から決まる。from/to を捨てるなら、上位を書き足すことになる。

## 2. 循環

緩い読みで 7 個の循環。19 個が循環の上にあり、132 個が有限の木を失う。

| 循環 | 1 個で断つノード |
|---|---|
| concept_expression, cscl, definition_compose_from_system, system | concept_expression か system |
| artifact_compose_from_model, weights, frozen_weights, model | どれでも |
| word, sentence, information_entity_compose_to_word | どれでも |
| axis, value | どちらでも |
| pre, post | どちらでも |
| law_rule, premise | どちらでも |
| base, state_relation | どちらでも |

最小の切断は 7 個（選び方 384 通り）。辺でも 7 本（192 通り）。
厳しい読みでは、system・pre と post・premise の循環が原子で切れ、4 個の循環、93 個、切断 4 個が残る。
from/to・new_kind・holds の参照も辺に数えると、循環は 11 個、切断は 12 個に増える（v_assume・v_derive・v_require・v_collect・v_sum が加わる）。

## 3. 同じ中身

- 厳しい読み: 277 個が 276 個の中身になる。同じになるのは process と staged の 1 組で、元の式の重複である。
- 緩い読みで原子を 0 個にすると、277 個が 117 個の中身になる。36 組、196 個が重なる。

原子 0 個での大きな組:
- 55 個が top: 動詞 53 個の全部と occurrent と any。基礎の関係 above・refer・depend・part・after・involve・exists・same も、書かれているのは引数の数だけで、核では top になる。
- 32 個: 「何かの始点に立つもの」。dependent・quality・same・information_entity・performer・component・run など。
- 13 個: 「何かの終点に立つもの」。kind・participant・depended・verb_ref など。
- 11 個: process・inference・experiment・performed・triggered など。
- 7 個: language・natural_language・realizable_entity・computed・frozen など。
- 反対の意味の語も重なる: gt・ge・lt・le・function 、earlier_one と later_one、language と natural_language は、それぞれ同じ組に入る。

語彙の区別は、動詞の区別に載っている。動詞を区別しているのは、核の外の from/to・holds・pre・post である。

## 4. 出発点

| 読み | 最小の原子の数 | どの選び方にも入る | 残りの選び方 |
|---|---|---|---|
| 厳しい | 92 | 87 | 96 通り |
| 緩い | 76 | 60 | 147456 通り |

どちらも最小の数であり、選び方は複数ある。下からの評価（互いに重なりのない必要箇所の合計）と、実際に全部が区別される選び方の数が一致した。全部の選び方を試し、すべてが 277 個を区別した。
- 緩い読みの 60 個は、動詞 53 個、occurrent、laws、expect、closed_world、distinct、learned、j_experience。種差が空なので、原子にするほかは上位と同じ中身になる。
- 残り 16 個は、循環の切断 7 個と、式が重なる組から 9 個: dependent・generically_dependent_continuant・specifically_dependent_continuant から 2 個、process/staged、extends/many、quant/with、opposite/via、cmp/value_part、always/holds、run/steps から 1 個ずつ。
- 緩い読みのグラフで参照先を持たないノードは、any を除くと occurrent の 1 個。continuant は「occurrent の時間的部分の終点に立つことを否定したもの」と書かれ、種差を持つ。

## 5. 展開した大きさ

構成子（top・narrow・原子）の数で測る。最小の原子の選び方の 1 つでの値。

| 読み | 最大の木 | 中央の木 | 1 ノードの共有後の最大 | 全体の共有後 | 全体の木の合計 |
|---|---|---|---|---|---|
| 厳しい | 115（at） | 4 | 30 | 277 | 3328 |
| 緩い | 184（form） | 7 | 33 | 277 | 6289 |

木は小さく収まる。ただし、これは動詞が大きさ 1 の原子である間の値である。種差 1 つごとに動詞が 1 回現れるので、動詞の定義の大きさは、種差の数だけ掛かる。

## Lean との照合

`rebuild/Library.lean` に 277 個を核の項として書き出した（厳しい読みと緩い読み。どちらも循環の切断を原子に足す）。
Rust の「同じ中身」と Lean の `Concept` の等しさは、2 つの読みそれぞれで、277 × 277 の全部の対で一致した（`#guard`）。
原子 0 個の 36 組のうち、有限の木を持つ 12 組は、組の中の等しさと組どうしの違いをカーネルで証明した。
残り 24 組は循環に届くノードの組で、木を無限に展開したときに同じ、という Rust だけの判定である。

## 記憶のノードを足した 315 個

核の外 98 個（個体を相手に取る 5 個を含む）。循環は、自分を参照する m_term が加わって 8 個。中身は厳しい読みで 314 個、原子 0 個で 137 個。最小の原子は 104 個と 86 個。最大の木は 136 と 208。

## 決めること

1. 動詞 53 個の定義をどう書くか。核の関係は概念なので、動詞に種差が付くまで、277 個の語彙は 117 個の中身に減る。
2. 7 個の循環のそれぞれで、どちらを先に定義するか。
3. 式が重なる 8 組（process と staged は厳しい読みでも重なる）を、1 つにまとめるか、種差を足すか。
