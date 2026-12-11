# 限界の確認 #69・#70: 実験E の軸の動詞の extends と、kind の値のノードの書き方

事前登録。この README と `Statements.lean`（命題は `sorry`）が最初の commit。証明は後の commit（`Proofs.lean`）。判定はしない（人が行う）。

## 確かめる限界
- **#69**: 軸の動詞の extends が、`v_measure` と kind の動詞（`v_kind_<k>`）の2種であること。軸の動詞 2 つが構造一致（Twin）になるかが、extends の選び方で決まること（extends の種類の数に依らず）を、Lean で述べ、証明する。
- **#70**: kind の値のノードの書き方が、`extends: magnitude` に名前リテラル `val: {text: <kind>}` を足す1つであること。値のノードの書き方（名前リテラル、`mod` の中身、リテラルなし）ごとに、値のノード2つが構造一致になるかと、それを終点にする軸の動詞が構造一致になるかを、Lean で述べ、証明する。

## 用語
- **構造一致（Twin）**: #49 の定義による。同じリテラル、同じ参照の数、同じ位置の参照が構造一致。ここでは、参照を、参照先の構造一致の類の番号に置き換えた抽象で扱い、`Node = (リテラル, 参照の類の列)` の2つの項目が等しいことを、構造一致とする。
- **値のノードの書き方**: kind ごとの値のノード（軸の動詞の終点）を、リテラル・`mod` の中身・参照のどれで区別するか。

## 資料
実験E（`exp/ax-axis-as-verb`）の README・結果（V1〜V8）。

## 命題（`Statements.lean`）
#69:
1. `twin_iff`: 構造一致は、リテラルと参照の類の列の等しさ。
2. `extends_decides_twin`: リテラル・始点・終点が同じ軸の動詞2つは、extends が等しいとき、かつそのときに限り構造一致。
3. `eight_identical_56`: 8 つの同じ軸の動詞の構造一致の順序つきの組は 56（実験E の V1 の誤りの数）。

#70:
4. `value_literal_separates`: 名前リテラルが違う値のノード2つは、構造一致でない。
5. `value_no_literal_twin`: リテラルなしで、参照が同じ値のノード2つは、構造一致。
6. `mod_form_separates`: `mod` の中身が違う値のノード2つは、構造一致でない。
7. `verb_twin_iff_value_class`: 軸の動詞2つ（extends・始点が同じ）は、終点の値のノードが構造一致のとき、かつそのときに限り構造一致。

## 限界（先に書く）
- 命題は、構造一致を、リテラルと参照の類の列の等しさに写した抽象の上のもの。検査器の構造一致（最大の双模倣）との対応は、#42 で扱う。

## 使い方
```
/root/.elan/bin/lean experiments/lim69_70_e/Statements.lean   # sorry の警告が出る
/root/.elan/bin/lean experiments/lim69_70_e/Proofs.lean       # 通る
```
