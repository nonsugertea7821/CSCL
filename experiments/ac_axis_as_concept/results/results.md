# 実験AC 結果: 軸を概念ノードにする（issue #39）

## 調べたこと
(1) 軸の `source`・値の種類を、ノードの式として書いたとき、既存の法則が定義の同じ軸の組をどれだけ検出するか。(2) 軸がノードのとき、`model` 軸の2つの書き換え（軸を除く、`truth` と同一視）を、ノードの書き換えだけで検査でき、検査器の実結果（`axes:` 節の形）と区別できなくなる組が一致するか。判定はしない。

## 世界の作り方・資料
main の `cscl/library`。(1) は、複製に軸ノードを書き込み `type_checker.py` を走らせた（F1 値の種類だけ、F2 F1 に鍵 `source`、F3 F2 に列挙の値の種類ノードと truth・model の軸ノード）。(2) は `run.py` の中で、検査器の `Tc.N` に軸ノード（F2 の形）を足し、`sig_classes` の `at`・`val` の鍵と `axis` の値にある軸名を、軸ノードの類に置き換えて計算した（`sig_classes_ax`）。(3) の実結果は、先の試行（`axes:` 節の形）を複製で再現した。手順は README のとおり。`run.py` は、`truth` の値が配列で辞書の鍵にできない誤りを、結果を見る前（実行時のエラー）に直した（commit を分けた）。

## 規模
ノード 267、軸 6（想定の `model` で 7）。軸ノード 7、値の種類ノード 2、担い手 2（`perfect_world`・`stable_world`）。ライブラリで `val` を使うノードは 3 つ。

## 語ごとの答え
### (1) 定義の形（検査器の実結果）
括弧の数は、違反した「組」の数（順序なし）。

| 変種 | 検査 | 失敗件数 | 法則ごとの件数 | 違反した組 |
|---|---|---|---|---|
| F1（値の種類だけ） | 失敗 | 48 | one_name 12、one_structure 12、specific 12、named_mod_share 12 | 数値の軸 4 本の全ての組（6 組）。named_mod_share は4つの軸ノードが `of` を共有（4 件） |
| F2（F1＋鍵 `source`） | 失敗 | 43 | one_name 12、one_structure 2、specific 12、named_mod_share 12 | one_name は同じ 6 組。one_structure は count と amount の1組だけ。エラー「語 {'source'} が、grammar.nodes に書かれていない」が、`source` を使う全ての軸ノードに出た |
| F3（F2＋列挙） | 失敗 | 53 | monotone 2、one_name 14、one_structure 2、specific 12、named_mod_share 12 | one_name は上の 6 組に、`model_value` と `truth_value` の1組が加わる。monotone は `model_value`・`truth_value` が `value` と区別できない（2 件）。one_structure は count と amount の1組だけ |

`text`（`literal`）の軸は、どの変種でも違反の組に入らなかった。

### (2) 統合（ノードの書き換えだけ）
「同じ類の組」は、`sig_classes_ax` の同じ類に入る、2つ以上のノード。

| 書き換え | 構造の類の数（ノード 277 のうち） | 軸ノードで同じ類の組 | 軸ノード以外で同じ類の組 |
|---|---|---|---|
| T0 書き換えなし | 277 | (amount, count) | なし |
| T1 `model` を除く | 274 | (amount, count) | (perfect_world, stable_world) |
| T2a `model`→`truth`（perfect=false） | 274 | (amount, count) | (closed_world, perfect_world) |
| T2b `model`→`truth`（perfect=true） | 274 | (amount, count) | (closed_world, stable_world) |
| T3 `amount` を `count` と同一視 | 277 | なし | なし |

### (3) 実結果（`axes:` 節の形、`one_name` に違反した組）
| 再現 | 検査 | one_name に違反した組 |
|---|---|---|
| ax1（`model` と2ノード） | 成功 | なし |
| ax2（軸と `val` を除く） | 失敗 8 件（monotone 2、one_name 2、one_structure 2、ほか） | (perfect_world, stable_world) |
| ax3（perfect=false） | 失敗 6 件 | (closed_world, perfect_world) |
| ax3'（perfect=true） | 失敗 6 件 | (closed_world, stable_world) |

(2) の T1・T2a・T2b の「軸ノード以外で同じ類の組」は、(3) の ax2・ax3・ax3' の `one_name` の組と、同じ組だった。

## 読めること
- 軸をノードにして値の種類だけを式にすると、既存の3つの法則（one_name・one_structure・specific）が、数値の軸 4 本の全ての組を検出する（F1）。`source` を鍵として足すと、one_structure は count と amount の1組だけを検出し、ratio・order とは分かれた（F2）。
- `source` を鍵として足す形は、検査器が受け付けない（`grammar.nodes` に書かれていない）。鍵を足しても、`one_name` と `specific` は鍵を読まず、F1 と同じ 12 件を出した。`one_structure` だけが、鍵を式の一部として読んだ（`sig_classes` が全ての鍵を見るため）。
- 列挙の値の種類ノード（`values: […]`）も、同じ理由で、`one_name` では `model_value` と `truth_value` が区別されず、`monotone` では `value` と区別されない。`one_structure` は、値のリテラルが違うので、2つを別の類に分けた。
- 統合した計算（2）で、`model` を除く書き換え（T1）と `truth` との同一視（T2a・T2b）が、ノードの書き換えだけで検査でき、区別できなくなる組は、検査器の実結果（ax2・ax3・ax3'）と同じだった（この世界の、この3つの書き換えについて）。
- T0 の軸ノードの組 (amount, count) は、定義が同じ2つの軸が、使う側の鍵でも同じ類になることを示す。T3 で `amount` を `count` と同一視しても、類の数は変わらない（`amount` の担い手が 0 のため）。

## 限界
- `source` は、検査器が鍵を受け付けない形でしか書けなかった。`mod` の既存の構文で書く形は試していない。F2・F3 の `source`・`values` を読むのは `sig_classes` だけで、他の法則は読まない。
- 統合（2）は `run.py` の計算で、検査器の変更ではない。参照（`at`・`val`・`cmp`）を軸ノードに置き換える変更は、検査器・実行器・ADR 0010 に触れる。この実験では試していない。
- 一致（2）と（3）は、`model`・`truth`・`closed_world`・`perfect_world`・`stable_world` の1つの世界の、3 つの書き換えだけ。担い手の少ない軸や、単位（円とドル）の担い手での一致は、この実験に入れていない。
- 値の対応づけは、2値の2通りだけ。n 値では n! 通りになる。
- F2 の `source` は構文を足している。軸の `source` が体系の外から持ち込まれた情報なのか、ノードの式に書ける情報なのかは、判定できていない。

## 記録の場所
ブランチ `exp/ac-axis-as-concept`、`experiments/ac_axis_as_concept/`（README、run.py、results/summary.json、results/results.md）。
