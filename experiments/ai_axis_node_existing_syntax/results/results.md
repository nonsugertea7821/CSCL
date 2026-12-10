# 実験AI 結果: 軸ノードを既存の構文だけで書けるか（issue #40、#39）

## 調べたこと
軸の `source`、値の種類（列挙を含む）、区別する情報（換算、発行国）を、検査器が受け付ける既存の構文だけで、軸ノードとして書けるか。書けたとき、定義が同じ軸の組を、既存の法則が検出するか。判定はしない。

## 世界の作り方・資料
main の `cscl/library` の複製に、変種ごとのノードを足して `type_checker.py` を走らせた。変種 I1〜I6 は README のとおり。追加の変種 I5b・I6b・I6c（理由は commit のメッセージ）: 1つのノードに足せる限定は1つだけ（法則 `single`）と分かったので、特徴を `extends` の連鎖で書く。元の結果は `summary_first.json`。`after` に対応する動詞は `v_come_after`。

## 規模
変種 9。ノードは変種ごとに 3〜8 個。

## 語ごとの答え
| 変種 | 内容 | 検査 | 失敗の中身（軸ノードの組は順序なし） |
|---|---|---|---|
| I1 | 値の種類だけ | 失敗 48 | 数値の軸 4 本の全ての組（6 組）が `one_name`・`one_structure`・`specific` で違反 |
| I2 | `source` を `mod` の2つ目の要素に | 失敗 37 | 「mod は並べない。限定は1つだけ」（`single`）6件。count と amount の1組が `one_name`・`one_structure` |
| I3 | `source` ごとの中間のノード（`axis_from_<source>`）を `extends` で連ねる | 失敗 27 | count と amount の1組。`monotone` 1 件（`axis_from_refer` が `axis` の限定を深めない）。`named_mod_share` 16 |
| I4 | 列挙の値の種類を、`with` が違うノードで書く | 失敗 9 | `truth_value`（`with: word`）が、既存の `literal` と同じ式になり、`one_name`・`one_structure`・`specific` で違反（組は truth_value と literal）。`named_mod_use` 1 |
| I5 | 換算を `mod` の2つ目の要素に | 失敗 22 | `single` 4 件。dollar と euro の1組が違反 |
| I6 | 発行国を `mod` の2つ目の要素に | 失敗 8 | `single` 4 件。`named_mod_share` 2 |
| I5b | 換算を `extends` の連鎖で（dollar・euro が yen の下位で、`v_depend` で yen を指す） | 失敗 8 | dollar と euro の1組が `one_name`・`one_structure`・`specific` で違反 |
| I6b | 発行国を `extends` の連鎖で書き、国のノード（japan・us）は `val: {text: …}` を持つ | **成功（失敗 0）** | なし |
| I6c | I6b で、国のノードが区別する式を持たない | 失敗 10 | `japan`・`us` が「式がない」。`monotone` 2、`one_name` 2、`one_structure` 4（`axis_dollar` と `axis_yen` の1組を含む） |

## 読めること
- 1つのノードに足せる限定は1つだけ（`single`）。軸の定義に複数の特徴（値の種類、`source`、換算、発行国）を持たせるには、特徴ごとに `extends` で連ねる必要がある（I2・I5・I6 が落ち、I3・I5b・I6b が連鎖の形）。
- `source` を中間のノードで書くと、ratio・order は count・amount と区別され、count と amount の1組だけが残る（I3）。
- 換算を `extends` の連鎖と `v_depend` で書けて、同じ換算先を持つ dollar と euro は、実際の検査器の `one_name`・`one_structure` で重複として検出された（I5b）。実験AD の `sig_classes_ax` の結果と同じ向き。
- 発行国を `v_depend` と国のノードで書き、国のノードが区別する式（`val: {text: JP}` など）を持てば、検査はすべて通り、円とドルの軸は区別される（I6b）。国のノードが区別する式を持たなければ、国のノードが「式がない」で止まり、円とドルは `one_structure` で同じ類になる（I6c）。実験AF の `asymmetric_issuer`・`symmetric_issuer` を、実際の検査器で再現した。
- 列挙の値の種類を、既存の値の種類（`literal`）と同じ式のノードで書くと、重複として止まる（I4）。

## 限界
- 変種は私が思いついた書き方の一部。書けなかったことは、書けないことの証明ではない。
- I6b の国のノードの区別は、`val: {text: JP}` というリテラル。リテラルで終わっている（実験AF のとおり、終点は原子の違い）。
- 軸の使用側（`at`・`val`・`cmp`・`axis:` が、軸ノードを指す形）は試していない。軸ノードが `axes:` 節の軸と並んで存在するだけで、実際の使われ方は変わらない。
- I3 の `monotone` 違反は、中間のノードの限定（`of: [v_refer, from]`）が、`axis` の限定を深める形になっていない私の書き方による可能性がある。

## 記録の場所
ブランチ `exp/ai-axis-node-existing-syntax`、`experiments/ai_axis_node_existing_syntax/`（README、run.py、results/summary.json、results/summary_first.json、results/results.md）。
