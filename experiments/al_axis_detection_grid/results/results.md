# 実験AL 結果: 軸を足す前は検査器が通し、足した後は検査器が落とす組

判定はしない。数と事実を「読めること」の前に置く。用語: 事前登録（README）の「証人の組」は、この結果では「軸 A を外しても検査の判定は変わらない、という主張の反例の組」（略して反例の組）と呼ぶ（CLAUDE.md の既存の語「反例」。README の元の語は残す）。

## 調べたこと
軸を足す操作の前と後で、同じプローブ（`with: y, at: {x の軸: …}` の限定を1つ持つノード）に対する検査器（CMT の型検査器、法則の評価）の判定が、「通る→落ちる」に変わる組 (x, y) がどれだけあるか。落とす法則はどれか。その組を、実験AK の D3（次元と換算）が誤りと言う組と照らす。

## 世界の作り方・資料
- **AL1**: CMT の HEAD。使われている軸 9 つのそれぞれについて、担い手を上位の軸に付け替えた世界（上位がなければ `axis` の鍵を除く）と比べる。
- **AL1h**: CMT の `ec0cadb^`（単位の軸の前）と `ec0cadb`（後）。それぞれの commit の検査器（どちらにも `at_axis` がある）。
- **併合（事後の測定、事前登録にない）**: HEAD に合成の `money_usd`（dollar）、`money_eur`（euro）を足した世界で、軸 A の担い手を、同じ種類の既存の軸 B に付け替えた世界と比べる。
- **AL2**: HEAD に、`subj.money` の複製の変種を1つ足した世界（1変種ごとに1つの世界）。原子の変更の部分集合（空、1つ、2つ）29 × 腕（軸は元のまま、新しい軸 `zq`）= 58 変種。
- **AL2abs**: 小さなランダムな体系 3000 個、乱数の種 固定。
- **AL3**: Lean（標準ライブラリのみ）。
- D3: 実験AK と同じ。換算 C0 = なし、C1 = days↔hours、dollar↔yen、euro↔yen。

## 規模
- AL1: 量の概念 25（組 600）。D3 が適用できる概念 9（組 72）。プローブ 221。
- AL1h: 両方にある量の概念 22（組 462）。
- 併合: 量の概念 27。
- AL2: 58 変種（例外 0）。基の世界の違反 0。
- AL2abs: 試行 789,457、升 96。AL3: 命題 7。

## 語ごとの答え
### AL1（HEAD）。検出と D3 の対応（組の数）
| 換算 | 検出あり・D3 誤り | 検出あり・D3 誤りでない | 検出なし・D3 誤り | 検出なし・D3 誤りでない | 検出なし・D3 適用外 |
|---|---|---|---|---|---|
| C0 | 64 | 0 | 0 | 8 | 528 |
| C1 | 60 | 4 | 0 | 8 | 528 |

### AL1。軸 A を外すと検出されなくなる組（反例の組）の数。括弧は D3 が誤りと言う組（C0 / C1）
| 軸 | 担い手 | 上位の軸 | 反例の組 | D3 誤り C0 | D3 誤り C1 |
|---|---|---|---|---|---|
| yen | 3 | amount | 18 | 18 | 18 |
| days | 2 | amount | 14 | 14 | 12 |
| cm | 1 | amount | 8 | 8 | 8 |
| sai | 1 | amount | 8 | 8 | 8 |
| hours | 1 | amount | 8 | 8 | 6 |
| people | 1 | amount | 8 | 8 | 8 |
| count | 9 | なし | 0 | 0 | 0 |
| order | 2 | なし | 0 | 0 | 0 |
| ratio | 5 | なし | 0 | 0 | 0 |
（外して新しく検出された組は、どの軸でも 0。）

### AL1h（履歴の1段）
前に検出 8 組、後に検出 64 組。前は通り後で落ちる組 58（例: age→height、age→money、days_overdue→hour）、前は落ち後で通る組 2。58 組のうち D3 が誤りと言う組: C0 で 58、C1 で 54（誤りでない 4）。

### 併合（事後。軸 A の担い手を B に付け替えると検出されなくなる組）
| 併合 | 組の数 | D3 誤り C0 | D3 誤り C1 | 例 |
|---|---|---|---|---|
| hours → days | 4 | 4 | 0 | hour↔days_overdue、hour↔days_since |
| days → hours | 4 | 4 | 0 | 同じ4組 |
| dollar → yen | 6 | 6 | 0 | money↔money_usd、money_usd↔monthly_fee、money_usd↔profit_gap |
| euro → dollar | 2 | 2 | 0 | money_eur↔money_usd |
| euro → yen | 6 | 6 | 0 | money↔money_eur ほか |
| sai → cm | 2 | 2 | 2 | age↔height |
（外して新しく検出された組は、どれも 0。）

### AL2（変種。表示語を変えて再実行した結果）
基と同じ構造の複製（空の変更、軸は元のまま）だけが基と同じ類。他の 57 変種は、基と同じ類でない。違反の出た法則（変種の数）:
- 軸は元のまま（29）: single 6、mod_with_fits_to 5、mod_with_fits_from 4、named_mod_share 4、named_mod_use 3、specific 2、one_name 1、one_structure 1。違反なし 11。
- 新しい軸 zq（29）: single 6、mod_with_fits_to 5、mod_with_fits_from 4、named_mod_share 4、named_mod_use 3。違反なし 11。specific・one_name・one_structure は 0。
- 軸の `axis` だけを `zq` に変える変種（腕の違いだけ）で新しく出た違反: 0（`named_mod_share` が出るのは、複製した限定の共有による）。
- 升（参照置換・参照数差の符号・リテラル置換・リテラル数差の符号。実際に入った 18 升。他の 18 升は、入る変種がなかった）ごとの法則: `single` は参照数差が + の升だけ（2つ目の限定を足した変種）。`mod_with_fits_from`・`mod_with_fits_to` は参照置換かリテラル置換のある升。`specific` は、複製（空の変更）と、参照数差・リテラル数差が + の1変種。参照数差が − で、リテラル置換のない変種は、違反が 0 か `named_mod_use`。
- 手順の修正: 初回（`al2_first.json`、元の手順）では、変種が基と同じ表示語を持つため、全 58 変種で `unique_in_domain` が落ちていた。表示語を変えて再実行した（`al2.json`）。他の法則の数は、2回で同じ。

### AL2abs（抽象の格子）
96 升（宛先の置き換え {なし、Twin な宛先へ、Twin でない宛先へ} × 参照数差 {−1、0、+1、+3} × リテラル値の置換 {なし、あり} × リテラル数差 {−1、0、+1、+3}）。基と区別されなかったのは、2 升だけ: 何も変えない（21,045 試行）、Twin な宛先への置き換えだけ（1,670 試行）。残り 94 升は、全ての試行で区別された。予測（リテラルの列の違い、参照の数の違い、宛先が Twin でない、のどれか）との不一致: 0 / 789,457。

### AL3（Lean）
7 命題すべて証明済み、`sorry` なし: Twin の対称性、リテラルの数・値の違いによる区別、参照の数の違いによる区別、参照の置き換えの宛先 Twin への帰着（`retarget_regress`、`retarget_to_twin`）、自己参照の Twin（`loop_twin`）。`#print axioms`: `retarget_regress` は `Classical.choice` を使い、他は `propext` のみ。

## 読めること
- 履歴の1段、HEAD の反事実のどちらでも、単位の軸には、検査器の判定が変わる反例の組がある（yen 18、days 14、他の単位の軸 各 8）。count・order・ratio は 0。
- 検出された組はすべて、単位の軸を持つ 9 つの概念どうしの組。単位の軸を持たない概念を含む組（528 組）は、検出されなかった。D3 が誤りと言う組（C0）は、全て検出された。
- 併合の測定の反例の組は、hours↔days、dollar↔yen、euro↔dollar・yen では、D3 が C0 では誤り、C1（換算あり）では誤りでない組と一致する。sai↔cm の組（age↔height）は、換算に依らず D3 が誤り。
- AL2 では、軸の宣言の文字列（`axis`）を変えるだけの変更は、新しい違反を出さず、複製が引き起こす `one_name`・`one_structure`・`specific` の違反をなくす。
- AL2abs・AL3: 区別できるかは、リテラルの値・数、参照の数、宛先の Twin かどうかだけで決まり、差の符号・大きさに依らない。検査器の違反の法則（`single`、`mod_with_fits_*`、`specific`）は、符号に依る（`single` は参照数差が + のときだけ）。
- 公理の層: 落とした法則（`at_axis`、`single`、`mod_with_fits_*`、`one_structure` など）は、置いた法則（ADR 0007 で公理）。この結果は、「いま置いている公理の集合のもとで」の観察。

## 限界
- プローブは `at_axis` が読む形（`at`）だけ。`cmp`・`val` を読む法則は測っていない。
- 反例の組は、反事実の世界との比較。履歴の中で軸が足された段は、`at_axis` のある1回だけ。他の軸の追加の commit の検査器には、`at_axis` がない。
- D3 の kind と換算の表は、外から入れたもの。人が誤りと決めた組の正解はない。
- 併合は、合成の `money_usd`・`money_eur`（`money` の複製）を含む。実在の概念ではない。
- プローブの一部は、法則 `layered` にも反応した（AL1 で 144、AL1h で 65 と 117）。`subj` の概念が `exp` の概念を参照するため。`at_axis` の検出には影響しないが、プローブは完全に無害でない。
- AL2 の変種は、`subj.money` の複製だけ。参照数差は ±1 の大きさだけ作れた（±3 は作れず、升に入らなかった）。リテラル数差が + の升は、`neg`・`at` の足し方による。
- AL2abs は、検査器でなく、Twin の定義の計算。判定できなかった命題は、なし。

## 記録の場所
ブランチ `exp/al-axis-detection-grid`、`experiments/al_axis_detection_grid/`（`README.md`、`run.py`、`post_hoc_merge.py`、`Statements.lean`、`Proofs.lean`、`results/` の `al1.json`、`al1h.json`、`al2.json`、`al2_first.json`、`al2abs.json`、`post_hoc_merge.json`、`results.md`）。
