# 動詞を 2 つの役で書く測定

仮説: 関係の実例 e を、始点の役と終点の役に立つものだけで記述すれば、動詞が定義になる。種差は ⟨役, 向き, 相手, 肯否⟩ で、出発点は 2 つの役と top だけ。
証明は `rebuild/Roles.lean`、数は `cscl roles-survey`（315 個は `--all`）が出す。対象は `rebuild/library_survey.md` と同じ 277 個。

## 結論

- from/to については成り立つ。原子 0 個のまま、中身は 117 個から 196 個に増え、最小の原子は 76 個から 53 個に減る。
- holds・pre・post については反証された。holds の行の多くは「同じ 2 つのものの間に、別の実例がある」という輪で、2 つの役の種差では書けないことを証明した。
- 直し方は 1 つで足りる。歩みの表に「自分の i の役のものから j の役のものへ走る実例」を加えると、holds の 1 行がちょうど種差 1 つになる。中身の一意性は、歩みの表が何であっても成り立つ。
- 基礎の関係 above・refer・depend・part・after・involve と exists の 7 個は、役から定義されず、出発点に残る。

## 読み方

下に行くほど書き方が増える。

| 読み | 加わる歩み |
|---|---|
| 役 | 始点・終点の 2 つの役と、その 2 つの向き（4 個）。holds・new・pre・post は落とす |
| 上位 | from と to の間の holds の行を、もう 1 つの上位とする |
| 行 | 3 つめの役 new と、役の対の歩み。holds の 1 行を種差 1 つとする |
| 前後 | pre と post を、遷移の前と後の行とする |
| 文面 | at・many・verbatim・val・quant・cmp・always・sometime を、中身を開かない印とする。元の式が区別するものの上の端 |

`holds` が to から from へ向かう動詞（v_come_before・v_not_before・v_perform・v_trigger・v_transfer・j_be・j_send）は、「上位」より下の読みで、使う側ごと両端を入れ替える。どちらの端を from と呼ぶかは、書き手の名付けだからである。
`with` を書かない `of` は、動詞の側の from/to が相手の種類を述べるので、相手を足さずに読む。

## 数

| 読み | 7 個の基礎の関係 | 書けるノード | 書ける動詞（53 のうち） | 中身 | 動詞の中身 | 最小の原子 |
|---|---|---|---|---|---|---|
| 核（前回） | top | 189 | 0 | 117 | 1 | 76 |
| 役 | top | 197 | 8 | 196 | 23 | 53 |
| 上位 | top | 218 | 29 | 201 | 24 | 54 |
| 上位 | 原子 | 218 | 29 | 226 | 36 | 44 |
| 行 | top | 230 | 39 | 235 | 39 | 37 |
| 行 | 原子 | 230 | 39 | 245 | 45 | 33 |
| 前後 | top | 244 | 53 | 241 | 43 | 34 |
| 前後 | 原子 | 244 | 53 | 251 | 49 | 30 |
| 文面 | top | 276 | 53 | 260 | 45 | 21 |
| 文面 | 原子 | 276 | 53 | 266 | 49 | 17 |

- 中身の数は、語彙のノードに原子を 1 つも置かないときの値。「原子」の行は、7 個の基礎の関係だけを出発点に足した値で、最小の原子は 7 個のほかに要る数。
- 最小の原子は、循環をすべて断ち、277 個をすべて区別する最小の数。下からの評価と同じ大きさで、実際にすべてを区別する選び方が、どの読みでも見つかった。
- 「書ける」は、そのノードに直接書かれた書き方がすべて歩みになること。`any` は数の外に置く。
- 記憶を足した 315 個では、中身は 137 個から、役の読みで 226 個、前後の読み（原子 7 個）で 284 個になる。

## 循環

- 前回の 7 個はすべて残る。加わるのは 4 個: kind_collection と v_collect、derived と v_derive、required と v_require、summand と v_sum。law_rule と premise の循環には v_assume が加わり、断つのに 2 個が要る。
- 循環は 11 個、循環の上に 28 個、最小の切断は 12 個。有限の木を失うノードは 132 個から、役と上位の読みで 161 個、行から下の読みで 162 個に増える。
- 加わった 4 個は、どれも「種類 K は動詞 v の端に立つもの、v の端は K」という形で、2 つが互いだけを述べる。v の端を K より上の種類で書けば消える。
- 循環に届くノードの「同じ中身」は、木を無限に展開したときに同じ、という Rust だけの判定である。

## 区別されずに残る動詞

「前後」の読みで 7 個を原子とすると、同じ中身の動詞は次の 4 組だけになる。4 組とも、元の式が両端の名前を除いて同じ定義を与えている。語彙の側の重複である。

| 組 | 元の式 |
|---|---|
| v_come_after と v_come_before | continuant どうしの after。向きだけが逆 |
| v_not_after と v_not_before | 同じく、after の否定 |
| v_involve と v_perform | occurrent と continuant の involve。向きだけが逆 |
| v_rely と v_transfer | any どうしの depend。向きだけが逆 |

これに伴い、later_one と earlier_target、later_target と earlier_one、involving と performed、participant と performer、not_earlier_one と not_later_target、not_earlier_target と not_later_one も同じになる。process と staged は、前回と同じく式そのものが重なる。
両端を入れ替えずに読むと（`--as-written`）、中身は前後の読みで 261 個、文面の読みで 276 個になり、区別は端の名前だけに載る。

読みの側が落とすために重なる組:
- 役だけの読み: 16 個の組（continuant から continuant への v_compose・v_come_after・v_express・v_agree・v_level・v_learn など）、6 個の組（any から any への p・v_above・v_rely・v_stage・v_transfer・v_trigger）、5 個の組（v_refer・v_measure・v_compute・v_perform・j_say）、v_assume・v_derive・v_require、v_x_neg・v_x_pos・v_x_pre、v_x_after と v_x_before、v_x_in と v_x_want。
- 上位の読み（原子 7 個）: 否定・new・逆向きの行を落とすので、12 個の組（v_agree・v_level・v_not_after・v_learn・v_freeze・v_vary・j_go など）、v_assume と v_derive、v_compute と j_say、v_x_neg と v_x_pre が残る。
- 行の読み（原子 7 個）: 前後だけが違う v_learn と v_freeze、v_vary と j_keep、j_go と j_put、v_assume と v_derive が残る。
- 基礎の関係を top とすると、行を書いても v_compose と v_come_after、v_refer と v_measure、v_x_neg と v_x_pre などが重なる。part と after の違いは、原子として足して初めて現れる。

動詞のほかに「前後」の読みで残る 13 組は、at・many・val・cmp・sometime などの印を落とすことによる。gt・ge・lt・le は、すべて別の中身になる。

## 証明したこと（Roles.lean）

- `Concept.ofTerm_eq_iff`・`Concept.ext`: 歩みの表 S が何であっても、中身が同じことと、概念が等しいことは同値。`formula_holds`・`same_holds`: 意味は「かつ・ある・でない」の式で、同じ中身は同じ意味を持つ。
- `tr_holds`・`tr_same`・`tr_entails`: 核の項を役の項に直す写しは、意味を保ち、中身の同じと違いを保ち、含意を両方向に保つ。
- `core_iff_free`: 核の 3 項の link が 2 つの役から出るのは、始点と終点の組み合わせが自由なとき、かつそのときに限る。1 つの実例が複数の始点と終点を対にして持つモデルは、実例を対ごとに分ければ同じ意味になる（`split_holds`）。
- `part_not_in_core`: 「始点を持つ実例である」を書けるのは役の項だけで、核の項より強い。
- `held_exact`: 役ごとに 1 つのものが立つとき、対の歩みは holds の行と同じ意味を持つ。別々の種差でも、同じ参与者について述べる。
- `genus_gives_held`・`held_not_genus`: 「上位は r」は「間に r がある」を導き、逆は破れる。上位の読みは、元の行より強いことを述べる。
- `Timed`: 前と後を持つ歩みの表でも、中身は一意である。

## 書けないことの証明

2 つのモデルの間に、すべての歩みを保ち、持ち上げもできる写像があれば、項は両者を区別できない（`Morph.holds`）。次のそれぞれについて、性質とその否定の両方が書けないことを示した。上の 4 つは、役に立つものが 1 つずつのモデルに限っても成り立つ。

| 性質 | 語彙での例 | 2 つの役 | 対の歩みと new を加えた表 |
|---|---|---|---|
| 両端の間に逆向きの実例がある | v_x_after・v_x_pre・v_x_neg・v_x_want（refer と逆向きの行） | 書けない（`reversed_unsayable`） | 書ける |
| 両端の間に種類 r の実例がある | holds のすべての行。否定は v_level・v_not_before | 書けない（`beside_unsayable`） | 書ける |
| 両端が、名のない同じ第三のものに届く | v_agree・v_sum・v_express | 書けない（`meet_unsayable`） | new に名を付ければ書ける。名のないままでは書けない（`meet_unsayable_wide`） |
| 両端に同じものが立つ | 語彙には用例がない形。法則 self_same_exists の same(x, x) | 書けない（`loop_unsayable`） | 書けない（`loop_unsayable_wide`） |
| 終点に立つものは 1 つ以下 | at の count: 1、gt: 1 | 書けない（`one_goal_unsayable`） | 書けない（`one_goal_unsayable_wide`） |

- 同じ向きの行だけを持つ動詞は、上位として書ける。複数の行（v_measure の refer と depend）も、種差の和になる（`both_holds`）。
- always の `self` は、1 つのものの exists を述べるので、参与者の種類として書ける。

## pre と post

1 つの状態の中の項は、別の状態で成り立つことを述べられない（`other_state_unsayable`）。動詞は 2 つに分かれる。
- 概念に属する部分: from・to・new_kind・holds。1 つの状態の中で読める。
- 遷移の体系に属する部分: pre・post・sometime・always。状態の上にある矢印とその両端を読む（`rebuild/Transition.lean`）。

2 つを同じ書き方で持つには、歩みに「今・前・後」を付ける。前後の読みでは、動詞 53 個のすべてが書ける。

## 決めること

1. 役の対の歩みと、3 つめの役 new を核に入れるか。入れると holds がそのまま種差になる。入れずに holds を上位と読むと、10 個の動詞が書けずに残る。
2. 基礎の関係 7 個を、出発点として認めるか。役だけから始める案では、part・after・depend などの違いが失われる。
3. 向きだけが逆の 4 組の動詞を、1 つにまとめるか。まとめると from と to の名前は書き方の側に移る。
4. 「どの役にもちょうど 1 つ立つ」を、すべての実例についての法則として置くか。置くと、対の歩みが holds の行と一致する。
5. 加わった循環で、動詞の端の種類を上の種類に書き換えるか。

## 基礎の関係の数（`cscl roles-survey --names`）

`base:` の関係 7 つの部分集合ごとに、残りを `top` とみなして、中身の数を数えた。全部を残したときは 251。

| 残す関係 | 中身の数 |
|---|---|
| なし | 241 |
| `part` | 248 |
| `depend`, `part` | 251 |

251 になる最小の組は 3 つある: `{depend, part}`、`{above, after, depend}`、`{above, after, part, refer}`。どの関係も、1 つだけ外すなら 251 のまま。
この数は、概念が互いに区別されることだけを測る。外した関係の意味が残ることは、測っていない。
