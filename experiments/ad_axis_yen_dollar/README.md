# 実験AD: 同じ量の2つの単位（円とドル）を、軸ノードの形で区別できるか（issue #39）

事前登録。この README と `run.py` が最初の commit。結果は後の commit（`results/`）に置く。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
実験AC は、軸をノードとして書くと、定義が同じ軸は既存の法則で重複と検出されることを示した。単位の軸（円・歳・センチ・人・日・時）は、CMT では `source: any`、`value: number`、`extends: amount` がすべて同じ定義で、名前だけが違う。同じ量（money）に円とドルの2つの軸が付く場合、軸ノードの形では、どの情報を式に足すと2つが区別できるか。足す情報ごとに、軸ノードの組と、軸を使うノードの組が、同じ構造の類（式を最後まで展開して同じ）になるかを数える。

## 資料
- CMT（`/home/user/cmt`、main の HEAD）。軸 12（ontology 6、`exp/src/subj.yaml` の単位 6）。`axis:` で軸を使うノードは `monthly_fee`・`profit_gap`・`money`（いずれも円）。
- 検査は CMT の `cscl/bootstrap/type_checker/type_checker.py` の `build()` で体系を組み、`T.N`・`T.AX` を JSON に出す。軸ノードの組・類の計算は、AC の `sig_classes_ax`（軸名を軸ノードの類に置き換える `sig_classes`）と同じ。
- 想定の世界（合成）: 軸 `dollar`（`source: any`、`value: number`、`extends: amount`、定義は `yen` と同じ）と、`money` の複製 `money_usd`（`axis: dollar`）。想定の軸 `euro`（`dollar` と同じ定義）と `money_eur`（V4 のみ）。

## 手順
### 0. 現在の仕組み（`axes:` 節の形）の実結果
CMT の複製に、(a) 何も足さない、(b) 軸 `dollar` と `money_usd` を足す、の2通りで `type_checker.py` を走らせ、成功/失敗と、失敗の中身を記録する。

### 1. 軸ノードの形（`run.py` の中の計算）
軸 12（合成では 13・14）それぞれを、軸ノード（`extends: axis`、値の種類、`source`、`extends`（鍵 `up`）で作る）にして、軸を使うノードの `axis`・`at`・`val` の軸名を、軸ノードの類に置き換えて、構造の類を計算する。軸ノードに足す情報の変種:

| 変種 | 足す情報 |
|---|---|
| V0 | なし（`source`・値の種類・`up` だけ） |
| V1 | `unit: <軸の名前>`（名前をリテラルで書く） |
| V2 | `kind: <何の量か>`（yen・dollar・euro は money、sai は age、cm は length、people は persons、days・hours は duration。ontology の軸には足さない） |
| V3 | V2 ＋ `convert: {to: <軸ノード>, ratio: <数>}`（dollar → yen 150、days → hours 24。片方向だけ書く） |
| V4 | V3 ＋ euro（`kind: money`、`convert: {to: yen, ratio: 150}`、担い手 `money_eur`） |

### 世界
- **W0**: CMT の HEAD そのまま。V0〜V3。
- **W1**: W0 ＋ `dollar`・`money_usd`。V0〜V3。
- **W2**: W1 ＋ `euro`・`money_eur`。V4。

### 測る量
各（世界、変種）で:
- 軸ノードのうち、同じ類に入る組（軸ノードどうし、順序なし）の数と、その組の名前。
- 軸ノード以外のノードのうち、同じ類に入る組（担い手の組）の数と、その名前。名前で軸を区別する今の形（`sig_classes_ax` に軸名の置き換えを渡さない）でも同じ数を数え、並べる。
- 軸ごとの担い手（`axis`・`at`・`val` で参照するノード）の数。

## 限界（先に書く）
- 軸ノードの鍵 `unit`・`kind`・`convert`・`up` は、検査器が読まない。区別を数えるのは `sig_classes_ax` の類だけで、検査器の法則（one_name など）ではない（AC で、`one_structure` だけが鍵を読むと分かっている）。
- `kind` の値（money など）は、リテラルの名前であって、概念ノードではない。
- 換算の `ratio` は、1通りの数だけを置く。為替の変動、双方向の整合は扱わない。
- CMT 以外の世界、円とドル以外の組（歳とセンチ以外）は、この実験に入れない。

## 使い方
```
python3 -I experiments/ad_axis_yen_dollar/run.py [CMT のルート]
```
