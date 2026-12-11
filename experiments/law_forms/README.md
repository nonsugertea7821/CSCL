# 実験: 区別を求める3通りの書き方（same・r_differ・r_mod_differ）の関係（issue #156、サブマイルストーン #153）

事前登録。この README と `Statements.lean`（`sorry`）が最初の commit。`run_b.py`・`run_c.py` は次の commit で置き、そのあとで初めて走らせる。判定は人が行う。案のどれが良いかは、判定しない。

## 出どころ
#150 で、区別を求める主張が3通りの書き方で現れた。(1) 規則の求める文が `same`（10 件。`one_structure`・`one_form` など）。(2) 求める文が導いた関係 `r_differ`（`one_name`）。(3) 求める文が導いた関係 `r_mod_differ`（`one_mod`）。この3通りが、同じ区別する公理の別の書き方か、別の型かを調べる。

## 用語（この実験で使う）
- **鍵の制約 KeyP(E, f)**: 関係 E で結ばれる、名前が違う2つ（u ≠ v）は、観察する関数 f の値が違う。∀ u v, E u v → u ≠ v → f u ≠ f v。E が全ての組なら、区別する公理 D(A, Σ)（#146）の一般形。
- **同一の制約 KeyS(E)**: 関係 E で結ばれる2つは、同じ名前である。∀ u v, E u v → u = v。規則の求める文が `same` のとき。
- **差の関係**: 集合値の関数 g（例: 式の集合）について、「v が持ち u が持たない要素がある」を lacks(u, v)、lacks の向きのどちらかが成り立つことを differ(u, v) とする（`r_lacks`・`r_differ` に対応）。

## 手順
- 手順 A（Lean）: `Statements.lean` の命題を証明する。(i) KeyP と KeyS の相互の書き換え。(ii) 差の関係 differ が、集合値の関数の値が違うことと同値。(iii) 同じ位置の限定（`one_mod` の前提 `r_same_slot`）で区別することが、位置との組で区別することと同値。(iv) E を狭めると制約は弱くなり、狭めた E の制約が成り立つのに、狭める前の制約が成り立たない例がある。
- 手順 B（ライブラリの実データ）: `type_checker.py` を複製に当て、探りの法則 `one_name_all`（`one_name` の前提 `r_pair` を、異なる全ての組に広げたもの。前提は、2つが存在し、同じでない。求める文は `r_differ`）を `syntax` の層に足して、違反の数を数える（`one_name` の違反は 0）。`r_pair` の組の数と、異なる全ての組の数を、検査器の関係から数える。
- 手順 C（各法則の前提の形）: 検査器が読む法則 `O["laws"]` のうち、求める文が `same`・`r_differ`・`r_mod_differ` の12件について、前提の関係名と変数の並びを表にし、(領域 E, 関数 f) の形に読む。

## 測る量
(A) 命題ごとの証明の可否と、依存する公理。(B) 探りの法則の違反の数、`r_pair` の組の数、異なる全ての組の数。(C) 12件の前提の関係名。

## 限界（先に書く）
- 手順 B は、`one_name` の領域を広げた1通りだけを測る。
- 手順 C の (E, f) への読みは、前提の関係名を人が読んだ結果に基づく。

## 使い方
```
cd experiments/law_forms && lean Proofs.lean
python3 -I experiments/law_forms/run_b.py
python3 -I experiments/law_forms/run_c.py
```
