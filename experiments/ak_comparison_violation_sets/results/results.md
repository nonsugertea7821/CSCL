# 実験AK 結果: 「誤った比較」の定義案が違反に置く組

判定はしない。表は数と事実。解釈は「読めること」に分けて書く。

## 調べたこと
「誤った比較」の定義案 D1（軸の同一性）、D2（含意）、D3（次元と換算）が、量の概念の順序つきの組 (x, y) の上で、どの組を違反に置くか。3つの違反の集合の一致とずれを並べる。

## 世界の作り方・資料
- **S0**: CMT の `ec0cadb^`（単位の軸を足す前。量の概念 22、使われている軸 amount・count・order・ratio・yen）。
- **S1**: CMT の HEAD（量の概念 25、使われている軸 cm・count・days・hours・order・people・ratio・sai・yen）。
- **S1＋合成**: S1 に `money_usd`（軸 dollar）、`money_eur`（軸 euro）を足した世界（量の概念 27）。
- 換算の変種: C0 = 換算なし、C1 = days↔hours、dollar↔yen、euro↔yen。
- D2 の `V`: S0 は CMT の記録（7 組）、S1 は HEAD を build して計算（9 組）。合成の世界では D2 を計算していない。
- 手順は事前登録（`README.md`、`run.py`）どおり。事後の集計（`post_hoc.py`、事前登録にない）を最後に分けて置いた。

## 規模
量の概念の順序つきの組は、S0 で 462、S1 で 600、S1＋合成で 702。
D3 が適用できる（両端の単位の軸から kind が分かる）概念は、S0（S1 の軸で kind を引く）と S1 で 9、S1＋合成で 11（組は 72、72、110）。残りの概念（accuracy、chain_length など、単位の軸を持たないもの）には、D3 の述語は何も言わない（違反に置かない）。

## 語ごとの答え（run.py、全ての組）
| 状態 | 換算 | 組 | D1 | D2 | D3 | どれにも入らない |
|---|---|---|---|---|---|---|
| S0 | C0 | 462 | 326 | 1 | 60 | 76 |
| S0 | C1 | 462 | 326 | 1 | 60 | 76 |
| S1 | C0 | 600 | 498 | 0 | 64 | 102 |
| S1 | C1 | 600 | 498 | 0 | 60 | 102 |
| S1＋合成 | C0 | 702 | 600 | — | 102 | 102 |
| S1＋合成 | C1 | 702 | 600 | — | 84 | 102 |

集合の重なり（組の数）:
| 状態 | 換算 | D1 だけ | D1 と D3 | D2 と D3（D1 に入らない） | D3 だけ |
|---|---|---|---|---|---|
| S0 | C0/C1 | 266 | 0 | 1（height→age） | 59 |
| S1 | C0 | 434 | 64 | 0 | 0 |
| S1 | C1 | 438 | 60 | 0 | 0 |
| S1＋合成 | C0 | 498 | 102 | — | 0 |
| S1＋合成 | C1 | 516 | 84 | — | 0 |
（S0 の「D3 だけ」59 組は、例: age→days_overdue、age→money。S0 では age と days_overdue の軸が同じ amount のため D1 は違反に置かない。）

`V` のうち、両端が量の概念でない組（D2 の対象の外）: S0 で 6 組（backlog_item→hypothesis、control_preservation→context_following、run→verb_ref、attendance→verb_ref、plan→verb_ref、position→opposite）、S1 で 9 組（utterance_quality→reliability、above_order→top_placement、exists_scope→reliability、ja_connective→top_placement、ja_readback→reliability、layer_placement→reliability ほか）。S0 で量の概念の両端の組は height→age の 1 組だけ。

## 事後の集計（post_hoc.py。D3 が適用できる概念だけの組）
| 状態 | 換算 | 組 | D1 と D3 | D1 だけ | どれにも入らない |
|---|---|---|---|---|---|
| S1 | C0 | 72 | 64 | 0 | 8 |
| S1 | C1 | 72 | 60 | 4（days→hours、hours→days 各2） | 8 |
| S1＋合成 | C0 | 110 | 102 | 0 | 8 |
| S1＋合成 | C1 | 110 | 84 | 18（days↔hours 4、dollar↔euro 2、dollar↔yen 6、euro↔yen 6） | 8 |
D3 だけが違反に置く組は、どの行にもない。どれにも入らない 8 組は、同じ軸・同じ kind の組（例: money↔monthly_fee、days_overdue↔days_since）。
（事後の集計の `S0_kind_from_S1_C0` の行は、S0 の概念に S1 の軸（sai・cm）を割り当てたのに D1 の軸の連鎖は S0 のものを使ったため、D1 の値が run.py の S0 と合わない。この行は使わない。）

## 読めること
- S0 で D2 が違反に置く量の概念の組は height→age の 1 組。この組は D1 が違反に置かず（両方 amount）、D3 が違反に置く（length と age）。3つの定義案が分かれる唯一の観察された組。
- S1（単位の軸あり）では、D2 の `V` に量の概念の組がない。D1 と D3 は、換算なし（C0）では、D3 が適用できる 72 組で同じ組を違反に置く（64 組）。
- 換算を置く（C1）と、D1 は変わらず、D3 だけ減る（S1 で 4 組、S1＋合成で 18 組）。D1 は、換算でつながる軸の組（days と hours、dollar と yen）も違反に置く。
- D1 と D3 の一致は、D3 の kind の表を単位の軸から引いたことによる（同じ情報から作った述語）。独立な一致の証拠ではない（限界に再掲）。
- D1 が違反に置く組の大半（S1 で 434 組）は、単位の軸を持たない概念（accuracy・count など）を含む組で、D3 は何も言わない。この組のうち、本当に誤った比較かどうかは、この実験では何も調べていない。
- D2 の `V` 6〜9 組は、量の概念の外（動詞、位置、順序、reliability など）に出る。D2 の述語が見ているものは、量の比較に限らない。

## 限界
- 3つの述語は、量の概念（`axis:` を持つノード）の組だけで比べた。比較が実際に書かれた式（`at`・`cmp`）の上では比べていない。
- 「誤り」の正解（人が誤りと決めた組）がない。この実験は、定義案同士の一致を見るもので、どれが正しいかの根拠を与えない。
- D3 の kind の表と D1 の軸は、同じ単位の軸から来ているため、一致は独立の確認ではない。D3 が適用できない概念（単位の軸なし）には、D3 の述語は何も言わない。
- D2 は観察された `V`（CMT の 805 ノードの世界）だけ。`V` に出ない誤りは見えない。合成の世界では D2 を計算していない。
- S0 での D1 の軸は、S0 の世界の軸（age と height はどちらも amount）。S0 での D3 は、S1 の軸から kind を引いた（S0 の世界に S1 の知識を持ち込んでいる）。
- 換算の変種は、置いた数のとおりに連鎖をたどるだけ。

## 記録の場所
ブランチ `exp/ak-comparison-violation-sets`、`experiments/ak_comparison_violation_sets/`（`README.md`、`run.py`、`post_hoc.py`、`results/summary.json`、`results/post_hoc.json`、`results/results.md`）。
