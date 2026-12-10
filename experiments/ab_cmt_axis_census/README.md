# 実験AB: CMT の軸の分化の census（issue #39）

**事前登録。** 観察の記録（案の良し悪しは判定しない）。CMT（`nonsugertea7821/cmt`、`/home/user/cmt`、`git fetch --depth=1500` で履歴を取得済み）の、現在の体系（HEAD）と履歴で、軸がどう定義され、どう使われているかを、すべて数える。

## 調べたこと
1. CMT の HEAD で、`axes:` 節を持つファイルと、軸の定義（名前、source、value、extends）の一覧。軸の上下（`extends`）の木の形（根、深さ、枝の数）。
2. 軸ごとの参照: ノードの `at`・`val`・`cmp`・`axis` での参照の数。
3. 履歴: 軸の定義が足された・変わった commit の一覧（日付、足された軸の名前、commit の題）。CSCL のライブラリ（HEAD）に入っている軸との対応。
4. 1歩の分化に足せる特徴は1つ（法則 single）のもとで、軸の分化を伴うノード（`axis` を持つ、または単位の軸を限定に持つ）が、どう書かれているか。

## 手順（run.py）
CMT の YAML（`cscl/library/**/*.yaml`、`exp/src/*.yaml`、領域のファイル）を `yaml.safe_load` で読み、`axes` 節と、ノードの限定を数える。履歴は `git log -G`/`git log -S` で、軸の定義行の追加を取り、ファイルの形が変わった時期（`spec/ontology.yaml` → `cscl/library/...`）は、両方のパスを見る。

## 測る量
軸の数（層・領域ごと）、`extends` の木の形、軸ごとの参照数、履歴の commit 数と、軸が足された日付の分布。

## 判定
しない。数と事実、限界を記録する。
