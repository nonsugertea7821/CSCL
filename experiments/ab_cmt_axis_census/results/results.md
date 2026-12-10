# 実験AB 結果: CMT の軸の分化の census（issue #39）

## 調べたこと
CMT の体系（HEAD）で、軸がどう定義され、どう使われているか。軸の上下（`extends`）の形、軸の定義が同じ組、ノードからの参照、軸ごとの区別（限定を除くと減る構造の類の数）、履歴で軸が足された時期。判定はしない。

## 世界の作り方・資料
CMT（`nonsugertea7821/cmt`、2026-12-08 時点の main、履歴は `git fetch --depth=1500` で 70 commit 分の軸のファイルを確認）。体系は、CMT の `cscl.yaml` と `exp/src`（主題の領域 `subj`）を、CMT の型検査器で build した（ノード 805、構造の類 805）。

## 規模
軸 12（ontology 層 6、主題の領域 `subj` 6）。ノード 805。

## 語ごとの答え
### 軸の定義と木（HEAD）
- ontology 層: count、amount、text、truth、ratio、order（CSCL のライブラリと同じ 6 つ）。
- `subj` 領域: yen、sai、cm、people、days、hours。6 つとも `source: any, value: number, extends: amount`。
- `extends` の木は、根 `amount` の下に 6 つの単位の軸。深さ 1。
- 定義（source、value、extends）が同じ軸の組: {count, amount}（1 組）、{yen, sai, cm, people, days, hours}（15 組）。合わせて 16 組。単位の軸 6 つは、名前と表示語（円の量、歳の量、…）以外の違いが、定義に無い。

### 参照と区別（CMT の体系 805 ノード）
`at`・`val`・`cmp` で参照する数（`axis_field` は、ノードの `axis:` 欄）と、軸の限定を除いたときに減る構造の類の数（区別）。

| 軸 | 参照 | 区別 |
|---|---|---|
| count | at 41、axis_field 9 | 8 |
| amount | at 11 | 2 |
| text | cmp 1 | 0 |
| truth | val 4、cmp 4 | 4 |
| ratio | axis_field 5 | 0 |
| order | at 2、axis_field 2 | 0 |
| yen | axis_field 3 | 0 |
| sai | axis_field 1 | 0 |
| cm | axis_field 1 | 0 |
| people | axis_field 1 | 0 |
| days | axis_field 2 | 0 |
| hours | axis_field 1 | 0 |

### 履歴（70 commit を確認）
| 日付 | 足された軸 |
|---|---|
| 2026-11-14 | count、order、ratio、text、truth（最初の分類） |
| 2026-11-15 | amount |
| 2026-11-18 | yen（money の単位。ac8ac33） |
| 2026-11-18 | sai、cm、people、days、hours（量の単位。ec0cadb） |

（2026-11-16 に amount が消え、11-17 に戻る記録がある。ファイルの移動（層に分ける、signature を self と same にする）で、確認するパスから外れた見かけで、実際に消されたかは確認していない。）

## 読めること
- 軸が足された要請は、2つの時期に集まる。11-14 の最初の分類（5 つ）と、11-18 の単位（6 つ。1 日で足された）。
- 単位の軸 6 つは、定義が互いに同じで、区別は名前と表示語にだけある。軸の限定を除いても、構造の類は減らない（区別 0）。単位の軸は、構造の類では区別を作っていない。CMT の記録では、単位の軸は過大拡張を止める規則（`at_axis` など）が読む。
- `count` と `amount` も、定義が同じ（CSCL のライブラリでも同じ）。区別は `count` が 8、`amount` が 2。どちらも参照され、区別を作っている。つまり、2つは使われ方（参照するノード）で違いが出ている。
- ontology 層の 6 つのうち、`text`・`ratio`・`order` は、構造の類の区別を作っていない（参照は少ない、またはある）。

## 限界
- 区別は、ノードの式の構造の類で測った。軸が規則（法則 `at_axis` など）を通して作る区別は、測っていない。単位の軸の区別 0 は、構造の類に限った結果。
- 履歴は、軸の節があるファイルのパスに限った（ファイルの移動で、見かけの欠落がある）。
- CMT の体系 1 つの観察。CSCL の言語の層は、ontology の 6 つだけを持つ。

## 記録の場所
ブランチ `exp/ab-cmt-axis-census`、`experiments/ab_cmt_axis_census/`（README、run.py、results/summary.json）。
