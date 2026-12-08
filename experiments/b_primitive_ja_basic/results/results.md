# 実験B 結果（手順は README.md、事前登録は d812e42）

`run.py` を1回走らせた結果。判定は人が行う。数は `results.json`。手順は変えていない。

## 世界の大きさ
| 世界 | 要素 | 原子（exists / refer / depend / part / after / involve） |
|---|---|---|
| L（事実のみ） | 4 | 0 / 1 / 2 / 0 / 0 / 0 |
| D1（pre+post+holds、7ノード） | 19 | 5 / 2 / 7 / 4 / 0 / 0 |
| D2（post+holds、7ノード） | 18 | 3 / 2 / 7 / 3 / 0 / 0 |

D の neg 原子（取らなかった数）: D1 5、D2 1。取らなかった原子（端が from・to・new 以外）: 0。

## 語ごとの答え（closed と raw は、どの世界でも同じだった）
| 語 | L | D1 | D2 | CMT #1101 |
|---|---|---|---|---|
| exists | 未決 | 分け（非孤立1） | 未決 | 定義（空） |
| refer | 未決 | 分け（非孤立1） | 分け（非孤立1） | 分け |
| depend | 未決 | 分け（非孤立0） | 分け（非孤立0） | 分け |
| part | 定義（空） | 分け（2組、非孤立1） | 分け（1組、非孤立0） | 分け |
| after | 定義（空） | 定義（空） | 定義（空） | 定義（空） |
| involve | 定義（空） | 定義（空） | 定義（空） | 定義（空） |

core（part・after・refer だけを保つ入れ替え）: depend は D1・D2 とも分け（非孤立0）、L は未決。exists は D1 で分け（非孤立1）、D2 で未決、L で未決。involve は定義（空）。

CMT の判定の式を機械的に当てた結果（併記。判定の意味は人が読む）:
- L: symmetry 判定しない、padoa 支持（1語も両方で決まらず、決まった語の答えが一致しただけ）、reduce_to_core 判定しない。
- D1: symmetry 支持、padoa 支持、reduce_to_core 反証。
- D2: symmetry 判定しない（exists 未決）、padoa 支持、reduce_to_core 反証。

## 観察
- L は、世界の要素が4個で、原子は refer 1・depend 2 だけだった（ja_basic の事実は v_use・v_presume の3行）。part・after・involve が「定義」と出たのは、どれも空の関係で、空と一致しただけ。この測りに足る事実が、この領域にない。
- D の7ノードの定義（j_come・j_go・j_put・j_keep・j_be・j_say・j_see のうち pre・post・holds を持つもの）は、after と involve を一度も使っていない（原子0）。この点は CMT の事実（after・involve 0）と同じ。
- depend が「分け」と出た組は、どれも他の語に一度も現れない要素どうしだった（非孤立0）。part も D2 では同じ。CMT の #1101 も、同じ注意を付けている。
- refer の分け（j_see.from と j_see.to）と、D1 の exists の分け（j_go.to と j_go.new）、D1 の part の1組（j_put.new と j_go.new）は、他の語に現れる要素どうしの組だった。
- exists は、CMT では事実が少なく定義（空）側に出たが、D では原子が3〜5あり、D1 では分け、D2 では未決になった。

## 限界
- D の要素は動詞の役の位置で、個体ではない。CMT の事実の世界（個体どうしの関係）とは別物の測りで、「ja_basic の特性」と言える範囲は限られる。
- D の世界は、7ノードの19個の要素しかない。分けが見つかるのは、小さな世界で要素どうしが区別されにくいことの影響を受ける。
- 探索は双子の入れ替えだけで、未決は導けることの証拠ではない。
- 継承された `pre`/`post`/`holds`（上位の動詞から受け継ぐもの）は D に入れていない。
