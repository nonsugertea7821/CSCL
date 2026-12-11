# 実験AX: 軸と kind の関係・換算の関係を、既存の構文で事実として書けるか（issue #50、サブマイルストーン #49）

事前登録。この README と `run.py` が最初の commit。`run.py` は、この commit の前に走らせていない。結果は後の commit（`results/`）。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
軸と kind の関係（例: yen → money）と、換算の関係（例: dollar と yen の間の比 150）を、既存の構文（`nodes`・`individuals`・`facts` の動詞の個体）だけで書けるか。書けるなら、検査器が受け付けるか。書いた事実が、構造の類（`sig_classes`）の計算に入るか（入るなら、軸の要素を区別する根拠になる）。書けないなら、足りない点（ADR 0001 の3点の1つ目: 何を書こうとして、足りなかったか）を記録する。

## 用語（#49 の定義による）
- **軸と kind の関係**: 軸の要素に、何の量かを1つ対応させる関係。
- **換算の関係**: 同じ kind の2つの軸の要素の間の、換算の比（またはなし）の関係。
- **軸の要素**: 軸を表すもの。形は3つ: `axes` 節の軸（現状。対照）、ノード（`extends: axis`）、個体（`{is: axis}`）。

## 資料
- 軸 8（yen・dollar・euro・sai・cm・people・days・hours）、kind 5、換算 3（dollar→yen 150、euro→yen 160、days→hours 24）は、実験AD の V2・V3 の表。比の値は例で、固定。
- 領域ファイル `axkind`（実験AP と同じ形。`CSCL_CONFIG` で `include` に足す）。検査器は `type_checker.build()` を呼び、`errors` と `syntax_facts()` と `sig_classes` を取る。

## 手順（`run.py`、変種ごとに検査器を1回走らせる）
軸の要素の形 F ∈ {axes, node, individual}。
- **B0**（F ごと、3 変種）: 軸の要素の定義だけ。事実なし。ベースライン。
  - axes: `axes:` 節に8軸（CMT の定義: `source: any, value: number, extends: amount`）。
  - node: `ax_<名>: {extends: axis, mod: {of: [v_compose, to], with: number}}`。
  - individual: `ax_<名>: {is: axis}`。
- **kind**（F × 既存の動詞 7、21 変種）: B0 に、kind のノード `quantity_kind`（`extends: quality, mod: {of: [v_level, from]}`）と、kind の個体 `k_<名>: {is: quantity_kind}` を足し、各軸に事実 `{is: <動詞>, from: <軸の要素>, to: k_<kind>}` を書く。動詞: `v_refer`、`v_depend`、`v_compose`、`v_measure`、`v_express`、`v_level`、`v_involve`。
- **conv**（F ∈ {node, individual} × 動詞 3 × 書き方 2、12 変種）: kind の変種（動詞 `v_refer`）に、換算の関係を足す。動詞: `v_depend`、`v_express`、`v_compose`。書き方: direct = `{is: <動詞>, from: <軸の要素>, to: <軸の要素>}`（比は書けない）、via = 換算の比の個体 `conv_<a>_<b>: {is: conversion_rate, val: {amount: <比>}}` を間に置く（`from` → 個体 → `to` の2つの事実）。
- 各変種の記録: 検査が通るか、誤りの数、法則ごとの数、最初の3件、ベースライン B0（同じ形）に無い新しい誤りの数、書いた軸・kind・換算の個体を含む事実の行数（`syntax_facts`）、構造の類が同じになる軸の要素の組（`sig_classes`）。

## 測る量
変種ごと: ok、誤りの数、新しい誤りの数と法則、軸の事実の行数、同じ類の軸の要素の組。形ごとの B0 との差。判定はしない。

## 限界（先に書く）
- 動詞は、既存の動詞のうち、位置の型が合いそうな 7 つ。網羅的でない。意味が合うかは見ない（検査が通るかだけ）。通っても、その動詞が「kind を持つ」の意味になる保証はない。
- `quantity_kind`・`conversion_rate` のノードの定義（`mod` の書き方）は、私が置いたもの。定義が検査に通らないとき、事実の問題でなく、定義の問題が出る（B0 に kind のノードを足さないので、kind の変種の誤りには、定義の誤りが混じりうる）。その場合は、定義を直して再実行し、元の run.py は `run_first.py` に残す（手順を変えた理由を commit のメッセージに書く）。
- 事実がノード（`axes`・`node` の形）を指すとき、「種類についての文は、その種類のすべてについて」と読まれる。個体を指すときは、個体についての文。この読みの違いは、検査の通過とは別に、意味を持つ。
- 検査器の挙動の測定。「軸を足す受理の規則」としての良し悪しは、判定しない。

## 使い方
```
python3 -I experiments/ax_kind_in_language/run.py
```
