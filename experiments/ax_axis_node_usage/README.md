# 実験B: 概念の `axis:`・`val`・`cmp`・`at`・`with` が、軸のノード・個体を指す形（issue #51、サブマイルストーン #49）

事前登録。この README と `run.py` が最初の commit。`run.py` は、この commit の前に走らせていない。結果は後の commit（`results/`）。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
実験AI は、軸をノードとして書く側だけを試した。使う側（概念が軸を指す5つの書き方）が、`axes` 節の軸の名前でなく、軸のノード・軸の個体を指す形を、検査器が受け付けるか。受け付けないなら、どの検査が、何を要求するか（誤りの文）。比べる相手は、同じ名前の軸を `axes` 節に書いた形（対照）。

## 用語（#49 の定義による）
- **軸の要素**: 軸を表すもの。形は3つ: `axes` 節の軸（現状。対照 F_axes）、ノード（`extends: axis`、F_node）、個体（`{is: axis}`、F_ind）。
- **使う側**: 概念の式のうち、軸の要素を指す箇所。ここでは5つ（下）。

## 資料
軸の要素は1つ（円。名前 `ax_yen`）。F_axes は `axes: {ax_yen: {display: 円の量, source: any, value: number, extends: amount}}`、F_node は `ax_yen: {display: 円の軸, extends: axis, mod: {of: [v_compose, to], with: number}}`、F_ind は `ax_yen: {is: axis, display: 円の軸}`（実験AX・AZ・AI と同じ書き方）。金額のノードは実験AZ と同じ `extends: magnitude, mod: {of: [v_measure, from], with: process}`。

## 手順（`run.py`、変種ごとに検査器を1回走らせる）
軸の要素の形 F ∈ {F_axes, F_node, F_ind}、使う側 U ∈ {U0, U1, U2n, U2i, U3, U4, U5}。3 × 7 = 21 変種。
- **U0**: 使う側なし（軸の要素の定義だけ）。その形のベースライン。
- **U1** `axis`: 金額のノード `fee: {..., axis: ax_yen}`。
- **U2n** `val`（ノード）: ノード `fee_val: {extends: magnitude, mod: ..., val: {ax_yen: 150}}`。
- **U2i** `val`（個体）: 個体 `my_fee: {is: magnitude, val: {ax_yen: 150}}`。
- **U3** `cmp`: ノード `fee_cmp: {extends: magnitude, cmp: [{axis: ax_yen, a: process, b: syntax, rel: differ}]}`（`a`・`b` は既存のノード）。
- **U4** `at`: ノード `fee_at: {extends: magnitude, mod: {of: [v_measure, from], with: process, at: {ax_yen: 100}}}`。
- **U5** `with`: ノード `fee_with: {extends: magnitude, mod: {of: [v_depend, from], with: ax_yen}}`（F_axes では `with` が軸でなく、`ax_yen` という名前のノードを指せないので、誤りの文を記録するだけ）。
- 各変種の記録: 検査が通るか、誤りの数、その形の U0 に無い新しい誤りの数と最初の3件、法則ごとの数。

## 測る量
変種ごと: ok、新しい誤りの数、最初の誤りの文。(形 × 使う側) の通る・落ちるの表。判定はしない。

## 限界（先に書く）
- 軸の要素は1つだけ。複数あるときの `one_structure` などは見ない（実験AX の B0 で出る）。
- 使う側は、上の5つ。他の書き方は試さない。
- 検査器の挙動の測定。「軸を足す受理の規則」としての良し悪しは、判定しない。

## 使い方
```
python3 -I experiments/ax_axis_node_usage/run.py
```
