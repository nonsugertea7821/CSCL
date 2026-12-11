# 限界の確認 #62・#63: 実験AX の kind の個体と、1つの軸に置く kind の数

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#62**: kind の個体が、`magnitude` の個体であること。kind の個体の定義の形（既存のノード `magnitude` の個体 / `mod` を持つ新しいノードの個体）で、法則 `named_mod_use`（名前のある中身は名前で書く）の誤りが決まることを、Lean の命題として述べ、証明する。
- **#63**: 1つの軸に置く kind が1つであること。事実の主語を決める規則（検査器 `type_checker.py` の事実を読む部分）と、「同じ主語・同じ関係・同じ動詞の事実が2つ以上あれば誤り」を写した抽象の上で、軸の要素の形（個体 / ノード）と、軸あたりの kind の数が、誤りの有無を決めることを、Lean の命題として述べ、証明する。

## 用語
- **主語**: 動詞の事実 `{is: v, from: a, to: k}` が、どの個体についての事実として読まれるか。検査器は、両方の位置に個体があれば始点 `a`、始点が個体でなければ終点 `k` を主語にする。
- **名前のある中身**: `mod`（修飾）の中身のうち、名前を付けた `mod` ノードとして既に定義されているもの。

## 資料
実験AX（`exp/ax-kind-in-language`）の README・結果と、検査器 `cscl/bootstrap/type_checker/type_checker.py`（事実を読む部分、「関係 … の事実が2つ以上ある」の誤り）、`cscl/library/syntax/syntax.yaml` の `named_mod_use`。

## 命題（`Statements.lean`）
#62:
1. `magnitude_def_no_error`: kind の個体を `magnitude` の個体で定義すると、`named_mod_use` の誤りは 0（名前のある中身の集合が何であっても）。
2. `inline_mod_def_error`: 中身 c が名前のある中身に含まれる `mod` を持つ新しいノードを kind の定義にすると、誤りは 1。
3. `definition_errors_remain`: 事実に誤りがなくても、中身が名前のある中身である `mod` を持つ新しいノードの定義の誤りは残る（実験AX の初回で、個体の変種すべてに1件ずつ混ざった）。

#63:
4. `one_kind_per_axis_ok`: 軸が個体で、同じ動詞の事実が軸あたり高々1つなら、誤りは 0。
5. `two_kinds_error`: 軸が個体で、同じ動詞・同じ軸に kind の事実が2つあれば、誤りがある。
6. `node_form_error`: 軸がノードのとき、軸あたりの kind が1つでも、2つの軸が同じ kind・同じ動詞の事実を持てば、誤りがある（同じ事実の集合は、軸が個体なら誤り 0）。

## 限界（先に書く）
- 命題は、事実の主語の決まり方、`named_mod_use` の判定、関係が動詞から決まること、を写した抽象の上のもの。検査器の実装との対応は、#42（抽象モデルと実装の対応）で扱う。
- 事実の意味づけ（#57）、軸の事実を読む法則（#55）は、この確認の範囲外。

## 使い方
```
/root/.elan/bin/lean experiments/lim62_63_ax/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim62_63_ax/Proofs.lean       # 通る
```
