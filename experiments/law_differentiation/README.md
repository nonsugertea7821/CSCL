# 実験: 区別する公理の分化を、言語でどう書けるか（案1・案2）（issue #154・#155、サブマイルストーン #153）

事前登録。この README が最初の commit。`run_a.py`・`run_b.py` は、次の commit で置き、そのあとで初めて走らせる。判定は人が行う。案のどれが良いかは、判定しない。

## 出どころ
人の判断（このセッション）: 軸の追加の受理は、区別する公理 D(A, Σ)（#146）の形で結論が出た。#146 で、`extends` と `mod` で分化させた形が、検査器の `grammar.laws`・`monotone`・`named_mod_share` で止まったのは、言語の欠陥だろう。#150 で、`law_rule` 213 件に下位の概念がないこと、`same` を求める 10 件が一意性制約・関数従属・反対称性に読めることを数えた。

## 事前に分かっていること（コードを読んだ事実）
- 法則の種類は、`syntax.yaml` で、`laws`（法則）から `extends` と `mod` で分化している: `law_rule: extends laws, mod {of: [v_assume, from], with: premise}`、`law_given: extends laws, mod {…, neg: true}`。
- 型検査器は、法則の種類を `KEYWORDS["laws"] = {law_rule, law_given}` として持つ。`check_grammar` は、(1) 文法の `laws` の語が、これと等しいこと、(2) 文法の `laws` の語が、`laws` の下位の概念の全部と等しいこと、を求める。`law_rule` の下位の概念を1つ足すと、(1) と (2) は同時に成り立たない。

## 案1の実験（#154）: `law_rule` の下位に、型ごとの概念を足す
- 手順 A（ライブラリだけの変更）: `law_rule` の下位に概念を足す。文法の `laws` を、変えない（V1）、下位の概念を足す（V1b）。検査器の誤りを記録する。
- 手順 B（検査器の最小の変更）: リポジトリの `cscl/` と `cscl.yaml` を、`results/tmp/repo/` に複製し、複製した `type_checker.py` を、次の2か所だけ変える（差分は `results/checker.patch` に残す）。(1) 文法の `laws` の語が `KEYWORDS["laws"]` を含めば足りる。(2) 法則の種類は、`extends` をたどって `law_rule`・`law_given` に着く概念まで許す。
- 概念（手順 B）: `constraint_law`（制約の法則: `law_rule` の下位。`mod {of: [v_require, from], with: required}`）、`derivation_law`（導出の法則: `mod {of: [v_derive, from], with: derived}`）、`unique_law`（一意性制約の法則: `constraint_law` の下位。求める文が `same` の文であることを、概念 `same_sentence`（`required` の下位。`mod {of: [v_refer, from], with: same_relation}`）で限定する）。
- 世界: #146 の W0〜W4。法則: #146 の LB と同じ規則を、`unique_law` の個体 `dax_ks_u` として書く。
- 測る量: (1) 現在の体系（個体の種類を変えない）の誤り（基準は 0）。(2) W0〜W4 での `dax_ks_u` の違反の数（#146 の LB と同じなら W1 だけ 2）。(3) 概念を足したことで出る誤りの数と法則の名前。

## 案2の実験（#155）: 型を宣言する構文から、規則を導く
- 手順 C: 規則の前提の関係の位置に、変数を書く（`{is: var1, from: var2, to: var3}`）と、検査器が何と言うか。
- 手順 D: 宣言の事実 `{is: v_key_by, from: 宣言の個体, to: 動詞}`（動詞は `v_refer`・`v_measure` など）を置き、領域の事実の3つの関係（`fact_verb`・`fact_from`・`fact_to`）を使う、宣言を読む一般の規則（根拠が動詞1つの場合と2つの場合）を書く。W0〜W4 で、違反の数が、#146 の LB と同じか。
- 手順 E: 同じ宣言で、`sig_class`（`one_structure` の根拠）を根拠に書けるか。構造が同じ2つのノードを持つ世界で、`one_structure` の違反と、宣言から導いた規則の違反を比べる。

## 限界（先に書く）
- 手順 B の検査器の変更は、このリポジトリの検査器の2か所に限る。実装としての正しさ（変更後の検査器が、他の入力でも元と同じ結果を出すこと）は、手順 B の測る量 (1) の範囲で見る。
- 概念 `same_sentence`・`same_relation` は、規則の中身（前提・求める文）と結びつけて検査されない、名前だけの分類になりうる。それを実験で確かめる（手順 B）。

## 使い方
```
python3 -I experiments/law_differentiation/run_a.py
python3 -I experiments/law_differentiation/run_b.py
```
