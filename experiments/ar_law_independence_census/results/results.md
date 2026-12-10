# 実験AR 結果: 法則（公理）の独立性の census（issue #41、M1）

1. **調べたこと**: 法則 L について、他の法則を通し L だけを破る世界（基準の世界への1回の変異）が見つかるか。見つかれば、L は他の法則から導けないことの証拠。見つからなければ、判定できなかったこと（導けることの証拠ではない）。
2. **世界の作り方・資料**: 基準の世界は `cscl.yaml` の範囲（ノード 267、法則 218。違反 0）。変異は 8 種（README）、乱数の種 0〜1199、1 変異 1 世界。法則は型検査器の `check_laws`（閉世界の評価）で読んだ。
3. **規模**: 変異 1,200（種類ごとに 141〜158）。検査器が止まった変異 0。違反が 0 の変異 205。所要 805 秒。

4. **語ごとの答え**

変異の種類ごとの、違反した世界の数:

| 変異 | 数 | 違反あり |
|---|---|---|
| add_node | 155 | 155 |
| del_mod | 155 | 151 |
| change_extends | 141 | 69 |
| dup_node | 148 | 148 |
| dup_display | 145 | 145 |
| change_end | 152 | 110 |
| add_mod | 146 | 136 |
| del_node | 158 | 81 |

法則ごと。「違反」はその法則を違反した変異の数、「だけ」はその法則だけを違反した変異の数（違反した法則の集合が {L}）。違反が 1 以上の法則は 20 件で、残りの 198 件は、どの変異でも違反しなかった。

| 法則 | 違反 | だけ |
|---|---|---|
| layered | 630 | 72 |
| one_structure | 293 | 1 |
| named_mod_share | 217 | 9 |
| one_name | 172 | 0 |
| monotone | 167 | 146 |
| single | 154 | 30 |
| mod_fits_from | 123 | 23 |
| mod_with_fits_from | 110 | 8 |
| mod_fits_to | 108 | 15 |
| named_mod_use | 102 | 0 |
| mod_with_fits_to | 76 | 3 |
| one_mod | 40 | 0 |
| mod_with_named | 37 | 0 |
| narrow_to | 35 | 7 |
| narrow_from | 32 | 6 |
| one_form | 31 | 0 |
| placed_deduced | 24 | 8 |
| kpart_antisymmetric | 2 | 1 |
| verb_ref_with_verb_from | 2 | 0 |
| specific | 1 | 0 |

この標本で、L を違反するとき必ず別の法則も違反した組（違反が 5 以上の法則）: one_mod ⇒ layered・one_structure、named_mod_use ⇒ layered、one_form ⇒ layered・one_structure。

5. **読めること**
   - 事実: 「だけ」が 1 以上の法則は 13 件（monotone、layered、single、mod_fits_from、mod_fits_to、named_mod_share、mod_with_fits_from、placed_deduced、narrow_to、narrow_from、mod_with_fits_to、kpart_antisymmetric、one_structure）。この 13 件は、検査器の読みと、この変異の範囲で、他の法則を通して L だけを破る世界がある。
   - 事実: 違反が 1 以上で「だけ」が 0 の法則は 7 件（one_name、named_mod_use、one_mod、mod_with_named、one_form、verb_ref_with_verb_from、specific）。判定できなかった（導けることの証拠ではない）。
   - 事実: 198 件の法則は、この変異では一度も違反せず、判定できなかった。変異の種類が、これらの法則の前提に当たる形（軸、実行の記録、個数の限定の規則など）を作っていない。
   - 事実: `layered` は 630 変異で違反した（`zz.` のノードを足す変異が、領域の外に置かれる効果を含む。実験AL と同じ混入）。layered の「だけ」72 は、その効果を含む。

6. **限界**: 1 回の変異の標本で、網羅ではない。法則の読みは型検査器の評価で、一階の理論 T の読み（ADR 0007）ではない。独立と言えるのは反例の世界が見つかった場合だけ（ADR 0005 §5）。「ある法則 L が違反すると必ず L' も違反」は標本の事実で、導けることの証拠ではない。198 件の未違反の法則に当てるには、法則の前提を満たす世界を作る変異（法則ごとの構成）が要る。

7. **記録の場所**: ブランチ `exp/ar-law-independence-census`、`experiments/ar_law_independence_census/`（README、run.py、results/{summary.json,results.md}。rows.json は除外）。
