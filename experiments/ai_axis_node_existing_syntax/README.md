# 実験AI: 軸ノードを既存の構文だけで書けるか（issue #40、#39）

事前登録。この README と `run.py` が最初の commit。結果は後の commit（`results/`）に置く。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
実験AC・AD では、軸ノードの `source`・列挙の値・換算を、検査器が受け付けない鍵（`source`・`values`・`unit`・`kind`・`convert`）で書いた。検査器が受け付ける既存の構文（`mod` のリスト、`extends` の連鎖、`with` で別のノードを指す）だけで、軸の `source`、値の種類（列挙を含む）、区別する情報（換算、発行国）を書けるか。書けたとき、定義が同じ軸の組を、既存の法則が検出するか。

## 資料
main の `cscl/library`（検査器は複製に対して走らせる）。動詞: `v_refer`（refer）、`v_compose`（part）、`v_depend`（depend）、`v_involve`（involve）。基礎の関係 `after` に対応する動詞は、ライブラリを調べて、あるものだけを使う。

## 手順（run.py）
複製の `cscl/library/syntax/syntax.yaml` の、ノード `value` の行のあとに、変種ごとのノードを足して `type_checker.py` を走らせる。検査の成功/失敗、失敗の件数、法則ごとの件数、違反した軸ノードの組（順序なし）、最初の失敗の文を記録する。変種:
- **I1（対照）**: 値の種類だけ（実験AC の F1。count・amount・ratio・order は `with: number`、text は `with: literal`）。
- **I2**: I1 に、`source` を、`mod` の2つ目の要素（`{of: [<動詞>, from]}`）として足す。refer → `v_refer`、part → `v_compose`、after → あれば対応する動詞（なければ省く）、any → 足さない。
- **I3**: `source` ごとの中間のノード（`axis_from_<source>`、`extends: axis`）を作り、軸はその下に `extends` で置く。
- **I4**: 列挙の値の種類を、ノード（`truth_value`・`model_value`、`extends: value`、`mod: {of: [v_refer, from], with: <既存のノード>}`、互いに `with` を変える）で書き、軸 truth・model がそれを `with` で指す。
- **I5**: 換算を `mod` の要素 `{of: [v_depend, from], with: axis_yen}` で書く（`axis_dollar`・`axis_euro` が `axis_yen` を指し、`axis_yen` は指さない）。
- **I6**: 発行国。国のノード（`japan`・`us`、`extends: information_entity`、区別する式は `val: {text: …}` などで書けるかを試す）を作り、`axis_yen` は `japan` を、`axis_dollar` は `us` を、`{of: [v_depend, from], with: <国>}` で指す。

## 測る量
変種ごとの、検査の成功/失敗、失敗の件数、法則ごとの件数、違反した軸ノードの組、最初の失敗の文。

## 限界（先に書く）
- 変種は、書き方の案の一部（私が思いつく範囲）。書けなかったことは、書けないことの証明ではない。
- 検査器が受け付けることと、概念として意味があることは、別（実験AD と同じ）。
- I6 の国のノードは、区別する式が書けない場合、その失敗を記録するだけで、書き方の修正は別の commit で、理由とともに足す。

## 使い方
```
python3 -I experiments/ai_axis_node_existing_syntax/run.py
```
