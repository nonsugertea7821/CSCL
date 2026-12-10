# 実験AC: 軸を概念ノードにする（issue #39）

事前登録。この README と `run.py` が最初の commit。結果は後の commit（`results/`）に置く。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
実験AA の案A（軸をノードにする）は「親と区別する式が無い」で落ちていた。軸の `source` と値の種類を式として書く形は試していない。次の2つを調べる。

1. **定義の形**: 軸の `source`・値の種類を、ノードの式として書けるか。書けたとき、既存の法則（one_name・one_structure・specific）は、定義が同じ軸の組をどれだけ検出するか（実験AA 案B の結果、count と amount の1組、と比べる）。
2. **統合**: 軸がノードになると、軸を使うノードの式の中の軸名を、軸ノードの類に置き換えて、構造の類（`sig_classes`）を計算できる。このとき、先の `model` 軸の2つの書き換え（軸を除く、既存の `truth` 軸と同一視する）が、ノードの書き換えだけで検査できるか。検査器の実結果（`axes:` 節の形での書き換え）と、区別できなくなる組が一致するか。

## 資料
- main の `cscl/library`（軸 6 つ、ノード 267）。
- 検査器 `cscl/bootstrap/type_checker/type_checker.py`（実結果の検査は、複製に対して走らせる）。
- 想定の軸 `model`（値 perfect・stable）と、これを使うノード `perfect_world`・`stable_world`（`extends: world`、`val: {model: …}`）。

## 手順
### 1. 定義の形（複製に書き込んで `type_checker.py` を走らせる。出力の失敗を、法則ごとと組ごとに数える）
- **F1**: 軸ごとにノード `axis_<名>`（`extends: axis`、`mod: [{of: [v_compose, to], with: <number|literal>}]`）。値の種類だけを式にする。軸 count・amount・ratio・order・text。
- **F2**: F1 に、`source: <もとの関係>` をノードの鍵として足す。検査器が鍵を受け付けない場合は、そのエラーを記録する（受け付けない場合の変更は、理由を commit のメッセージに書き、F2 は消さない）。
- **F3**: F2 に、列挙の値の種類のノード（`truth_value`、`model_value`。`extends: value`、鍵 `values: […]`）と、`truth`・`model` の軸ノードを足す。

各変種で記録する量: 検査の成功/失敗、失敗の件数、法則ごとの件数、違反した軸ノードの組（順序なしで数える）、受け付けなかったときのエラー文。

### 2. 統合（`run.py` の中で、検査器の `Tc.N` に軸ノードを足して計算する）
`sig_classes_ax`: `sig_classes` と同じ計算で、`at`・`val` の鍵と `axis` の値にある軸名を、軸ノードの類に置き換える。軸ノードは F2 の形で足す（count・amount・ratio・order・text・truth・model）。

書き換え（ノードの書き換えだけ）:
- **T0**: 書き換えなし。
- **T1**: `model` の軸ノードと `model_value` を除き、`perfect_world`・`stable_world` の `val` から `model` を除く。
- **T2a**: `model` の軸ノードを除き、`val: {model: perfect}` → `{truth: false}`、`{model: stable}` → `{truth: true}`。
- **T2b**: 同じく、perfect → `{truth: true}`、stable → `{truth: false}`。
- **T3**: `amount` を `count` と同一視（軸ノード `amount` を除き、鍵 `amount` を `count` に置く）。

各書き換えで記録する量: 構造の類の数、同じ類に入るノードの組（軸ノードの組と、それ以外の組を分けて）。

### 3. 実結果との照合
先の試行（`axes:` 節の形）を複製で再現する: ax1（`model` 軸と2ノード）、ax2（軸と `val` を除く）、ax3（`truth` と同一視、T2a と同じ対応）。ax4 相当の T2b も同じ形で走らせる。`one_name` に違反した組（順序なし）を、T1・T2a・T2b の同じ類の組と並べる。一致する・しないを、そのまま記録する。

## 規模の想定
軸 6 つ（想定の `model` を足して 7）、ノード 267 + 軸ノード 7 + 値の種類 2 + 担い手 2。

## 限界（先に書く）
- ノードの `source` を鍵で書く F2 は、構文の追加を伴う。`source` を既存の構文（`mod`）で書く形は、この実験では試さない。
- 統合は `run.py` の中の計算で、検査器の変更ではない。
- 担い手は、ライブラリにある `val` 3 つと、想定の2つだけ。単位（円とドル）の担い手は、この実験に入れない。
- 値の対応づけは、2値の2通りだけ（n! 通りの全探索は、この実験に入れない）。

## 使い方
```
python3 -I experiments/ac_axis_as_concept/run.py
```
