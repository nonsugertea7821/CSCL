# 限界の確認 #62・#63 結果: 実験AX の kind の個体の定義と、1つの軸に置く kind の数

判定はしない（人が行う）。事前登録は README（最初の commit）。

## 調べたこと
- **#62**: kind の個体の定義の形（既存のノード `magnitude` の個体 / `mod` を持つ新しいノードの個体）と、法則 `named_mod_use` の誤りの関係。
- **#63**: 軸の要素の形（個体 / ノード）と、軸あたりの kind の数が、「関係の事実が2つ以上ある」の誤りを決めるか。

## 世界の作り方・資料
検査器 `type_checker.py` の、動詞の事実を読む部分（両方の位置に個体があれば始点が主語、始点が個体でなければ終点が主語、主語・関係・動詞が同じ事実が2つ以上あれば誤り）と、`syntax.yaml` の `named_mod_use` を、Lean の定義に写した（`Statements.lean`）。事実は (動詞, 軸, kind) の3つ組、軸の要素の形は個体かノード、kind の個体の定義の形は `magnitude` の個体か、中身 c の `mod` を持つ新しいノード。実験AX の結果（`exp/ax-kind-in-language`）と、この定義を照らした。

## 規模
Lean の定義 6、命題 6（`Proofs.lean`、`sorry` なし）。

## 語ごとの答え
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `magnitude_def_no_error` | kind の個体を `magnitude` の個体で定義すると、`named_mod_use` の誤りは 0 | propext、Classical.choice、Quot.sound |
| `inline_mod_def_error` | 中身 c が名前のある中身に含まれる `mod` を持つ新しいノードの定義は、誤り 1 | 同上 |
| `definition_errors_remain` | 事実に誤りがなくても、その定義の誤り 1 は残る | 同上 |
| `one_kind_per_axis_ok` | 軸が個体で、同じ動詞の事実が軸あたり高々1つ（重複なし）なら、誤りは 0 | 同上 |
| `two_kinds_error` | 軸が個体で、同じ動詞・同じ軸に kind の事実が2つあれば、誤りがある | 同上 |
| `node_form_error` | 軸あたりの kind が1つの事実の集合で、軸が個体なら誤り 0、ノードなら誤りがある（例: 2つの軸が同じ kind を持つ） | なし |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- kind の個体を `magnitude` の個体にしたとき、`named_mod_use` の誤りは出ない。`mod` を持つ新しいノードを定義すると、事実とは別に、定義の誤りが 1 つ出る。実験AX の初回（`summary_first.json`）で、個体の変種すべてに1件ずつ混ざった誤りが、これに当たる。
- 軸が個体のとき、誤りの有無は、同じ動詞の事実が軸あたり1つ以下かで決まる。kind を2つ置くと誤りになる。
- 軸がノードのとき、同じ事実の集合は、kind の個体が主語になるので、2つの軸が同じ kind を持つだけで誤りになる。実験AX の node・axes の変種の「関係 continuant の事実が2つ以上ある」と同じ形。

## 限界
- 命題が、事実の主語の決まり方、`named_mod_use` の判定、関係が動詞から決まること、を写した抽象の上のものであることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim62-63-ax`、`experiments/lim62_63_ax/`（README、Statements.lean、Proofs.lean、results/results.md）。
