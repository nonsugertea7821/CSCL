# 実験AZ: 軸を個体にした形の、使う側と、重複・矛盾した事実の扱い（issue #53、サブマイルストーン #49）

事前登録。この README と `run.py` が最初の commit。`run.py` は、この commit の前に走らせていない。結果は後の commit（`results/`）。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
実験AX（#50）は、軸を個体（`{is: axis}`）にした形で、軸と kind の関係・換算の関係を事実として書けて、検査が通ることを示した。同時に、個体の形では、定義が同じ個体が8つあっても検査が通った。この実験は、残りの3点を測る。
1. 使う側（概念のノード）が、軸の個体を指せるか（`axis: <個体>`、`mod` の `with: <個体>`）。
2. 個体から軸の個体への事実（金額の事例が、軸に依存する）が書けるか。
3. 軸の個体が別名（事実がすべて同じ）でも、換算の関係が矛盾（同じ2つの軸の間に、比が2つ）でも、検査が通るか。

## 資料
基準 D0: 実験AX の個体の形（`ax_yen`・`ax_dollar`（`{is: axis}`）、kind の個体 `k_money`、換算の比の個体 `conv_dollar_yen`（`val: {amount: 150}`）、kind と換算の事実。動詞は `v_refer`・`v_depend`）。領域ファイル `axkind`。

## 手順（`run.py`、変種ごとに検査器を1回走らせる）
| 変種 | 足すもの |
|---|---|
| D0 | なし（基準） |
| D1c | 対照: 概念 `fee_ctl`（`extends: magnitude`、`mod: {of: [v_measure, from], with: process}`、`axis: amount`）。既存の軸 `amount` を指す |
| D1 | 概念 `fee_yen`（D1c と同じ形）で `axis: ax_yen`（軸の個体を指す） |
| D2 | 概念 `fee_dep`（`mod: {of: [v_depend, from], with: ax_yen}`）。個体を `with` に書く |
| D3 | 個体 `my_fee`（`{is: magnitude}`）と、事実 `{is: v_depend, from: my_fee, to: ax_yen}` |
| D4 | 個体 `ax_yen2`（`{is: axis}`）と、`ax_yen` と同じ kind の事実（別名） |
| D5 | 個体 `conv_dollar_yen2`（`val: {amount: 155}`）と、ドル→円の2つ目の換算の事実（矛盾する換算） |
各変種の記録: 検査が通るか、誤りの数、D0 に無い新しい誤りの数と法則、最初の3件、軸の個体を含む事実の行（`syntax_facts`）。

## 測る量
変種ごと: ok、誤りの数、新しい誤りの数と法則、軸の個体を含む事実の行。D1 と D1c の差、D4・D5 と D0 の差。判定はしない。

## 限界（先に書く）
- 動詞は `v_refer`・`v_depend`・`v_measure` に限る。概念の形は、実験AD の金額（`money`）と同じ。
- 検査器の挙動の測定。意味が合うか、受理の規則として良いかは、判定しない。

## 使い方
```
python3 -I experiments/az_axis_individual_usage/run.py
```
