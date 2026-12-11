# 実験 E: 軸そのものを動詞にする形を、既存の構文で書き、検査器を走らせる（issue #54、サブマイルストーン #49）

事前登録。この README と `run.py` が最初の commit。`run.py` は、この commit の前に走らせていない。結果は後の commit（`results/`）。判定はしない（人が行う）。閾値は置かない。

## 調べたこと
軸を動詞（位置は担い手 `from` と値 `to`）にする形を、既存の構文（`nodes` の動詞の定義）で書けるか。書けるなら、(1) 検査器が受け付けるか、(2) 単位軸（円・ドル・ユーロ）の動詞が、構造の類（`sig_classes`、構造一致 Twin の類）で同じになるか、(3) 構造一致の2つを禁じる法則 `one_structure` と、`unique_in_domain` など動詞に掛かる法則が、軸の動詞に何を要求するか、(4) 別名の動詞（既存の軸の動詞と、式がすべて同じ）と、本当に新しい軸の動詞が、検査器の誤りで区別されるか。実験AX・AZ の個体の形（軸 = `{is: axis}` の個体）と、同じ観点で並べる。

## 用語（#49 の定義による）
- **構造一致（Twin）**: 2つのノードが、式を最後まで展開すると同じになること（同じリテラル、同じ端の数、同じ位置の参照が構造一致）。法則 `one_structure` は、構造一致の2つのノードを、同じ名前で書くよう要求する。
- **軸の動詞**: 軸そのものを動詞にしたもの。担い手が `from`、値が `to`。例: `v_ax_yen`（円で量る）。
- **kind**: 軸が何の量か（金額・年齢・長さ・人数・時間の長さ）。

## 資料
- 軸 8（yen・dollar・euro・sai・cm・people・days・hours）、kind 5、換算 3（dollar→yen 150、euro→yen 160、days→hours 24）は、実験AX と同じ。
- 領域ファイル `axverb`。検査器は `type_checker.build()`。`errors`・`syntax_facts()`・`sig_classes` を取る。
- 軸の動詞の書き方（変種ごとに、足りない点を足す）:
  `v_ax_<名>: {display: <名>で量る, extends: v_measure, from: continuant, to: <値のノード>}`。

## 手順（`run.py`、変種ごとに検査器を1回走らせる）
- **G0 基準**: 軸なしの領域（領域の個体と `v_use`・`v_presume` の事実だけ）。ベースライン。
- **G1 個体の形（対照）**: 実験AX の B0 individual と同じ。軸 8 の個体 `{is: axis}`。
- **V1 display だけが違う**: 8 つの軸の動詞を、`display` だけを変えて書く（`to: magnitude`、他は同じ）。
- **V2 値のノードを kind ごとに分ける**: V1 に、kind ごとの値のノード `kmag_<k>: {display, extends: magnitude}` を足し、軸の動詞の `to` をその kind のノードにする。
- **V3 軸ごとの名前リテラル**: V2 の各動詞に `val: {text: <名>}` を書く（書き方 3a）。別の書き方 3b: `verbatim: true` と `val: {text: <名>}`。
- **V4 kind の動詞の下**: kind ごとの動詞 `v_kind_<k>: {extends: v_measure, from: continuant, to: kmag_<k>}` を置き、軸の動詞を `extends: v_kind_<k>` にする（V3 の `val` つき）。軸の階層（円の量は量でもある）を、動詞の `extends` で書けるかを見る。
- **V5 使う側と換算**: V3 に、(a) 使う側のノード `fee_yen: {extends: magnitude, mod: {of: [v_ax_yen, from]}}`、(b) 軸の動詞を指す事実 `{is: v_ax_yen, from: my_fee, to: my_value}`（個体 `my_fee`・`my_value`）、(c) 換算の比の個体 `conv_dollar_yen: {is: magnitude, val: {amount: 150}}` を、軸の動詞の間に置く事実（`v_depend`: `v_ax_dollar` → 個体 → `v_ax_yen`）、を足す。それぞれ別の変種（5a・5b・5c）。
- **V6 別名**: V3 に、`v_ax_yen2`（`display` だけが違い、式がすべて `v_ax_yen` と同じ）を足す。
- **V7 本当に新しい軸**: V3 に、`v_ax_gbp`（`val: {text: gbp}`、`to: kmag_money`）を足す。
- **V8 名前リテラルを変えた別名**: V3 に、`v_ax_yen2`（`val: {text: yen2}`、他は `v_ax_yen` と同じ）を足す。
- 各変種の記録: 検査が通るか、誤りの数、法則ごとの数、最初の3件、基準（G0）に無い新しい誤りの数、軸の動詞（`v_ax_` を含む名前）の構造の類で同じになる組（`sig_classes`）。

## 測る量
変種ごと: ok、誤りの数、新しい誤りの数と法則、軸の動詞の構造の類（同じ類の組）。変種ごとの G0・G1 との差。判定はしない。

## 限界（先に書く）
- 動詞の `extends` は `v_measure`（と、V4 の kind の動詞）に限る。他の動詞（`v_refer` など）では試さない。
- 値のノードは `magnitude` の下位。数値を持つ値の型（軸の `value: number`）の書き方は、1つだけ。
- 使う側の書き方は、`mod: {of: [動詞, from]}` と事実の2つ。他の使い方は試さない。
- 検査器の挙動の測定。「軸を足す受理の規則」としての良し悪しは、判定しない。

## 使い方
```
python3 -I experiments/ax_axis_as_verb/run.py
```
