# 限界の確認 #69・#70 結果: 実験E の軸の動詞の extends と、kind の値のノードの書き方

判定はしない（人が行う）。事前登録は README（最初の commit）。事前登録の `Statements.lean` は、標準ライブラリに無い `List.Forall₂` を使って、最初の commit ではコンパイルが通らなかった。同じ意味（同じ位置の参照の類が等しい）を長さと添字で書き直した（命題は変えていない。後の 2 つの commit に理由がある）。

## 調べたこと
- **#69**: 軸の動詞 2 つが構造一致（Twin）になるかが、extends の選び方で決まるか。extends の種類の数に依るか。
- **#70**: kind の値のノードの書き方（名前リテラル、`mod` の中身、リテラルなし）ごとに、値のノードと、それを終点にする軸の動詞が構造一致になるか。

## 世界の作り方・資料
構造一致を、ノード = (リテラル, 参照先の類の番号の列) の2つの項目が等しいことに写した（`Statements.lean`）。軸の動詞 = (リテラル, [extends, 始点, 終点の類])。実験E（`exp/ax-axis-as-verb`）の V1〜V8 と照らした。

## 規模
Lean の定義 4、命題 7（`Proofs.lean`、`sorry` なし）。extends・kind の数は、任意（実験E は軸 8、kind 5）。

## 語ごとの答え
| 命題 | 内容 | 依存する公理 |
|---|---|---|
| `twin_iff` | 構造一致は、リテラルと参照の類の列の等しさ | propext |
| `extends_decides_twin` | リテラル・始点・終点が同じ軸の動詞2つは、extends が等しいとき、かつそのときに限り構造一致 | propext |
| `eight_identical_56` | 同じ軸の動詞 8 つの構造一致の順序つきの組は 56 | propext、Classical.choice、Quot.sound |
| `value_literal_separates` | 名前リテラルが違う値のノード2つは、構造一致でない | propext |
| `value_no_literal_twin` | リテラルなしで参照が同じ値のノード2つは、構造一致 | propext |
| `mod_form_separates` | `mod` の中身が違う値のノード2つは、構造一致でない | propext |
| `verb_twin_iff_value_class` | 軸の動詞2つ（extends・始点が同じ）は、終点の値のノードが構造一致のとき、かつそのときに限り構造一致 | propext |

反例を作った命題、判定できなかった命題は、なし。

## 読めること
- extends が異なる軸の動詞は、他が同じでも構造一致でない。extends が同じなら、display が違っても構造一致（V1 の 56 件は、8 つの同じ軸の動詞の順序つきの組 8 × 7 に当たる）。extends が `v_measure` と kind の動詞の2種でなくても、この性質は変わらない。
- 値のノードは、名前リテラルでも `mod` の中身でも、区別する項目が違えば構造一致でなくなる。リテラルも中身も同じなら構造一致で、実験E の初回の 5 つの値のノードがこの形。
- 軸の動詞の構造一致は、終点の値のノードの構造一致と一致する（V2、V3a の結果と同じ向き）。

## 限界
- 命題が、構造一致を、リテラルと参照の類の列の等しさに写した抽象の上のものであることが限界であることを #42 で Lean を用いて証明する。

## 記録の場所
ブランチ `exp/lim69-70-e`、`experiments/lim69_70_e/`（README、Statements.lean、Proofs.lean、results/results.md）。
