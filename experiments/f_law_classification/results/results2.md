# 実験F 結果（二度目の分類。自動生成。基準は README の「二度目の分類」）

法則 218 件（law_rule 213、law_given 5）。閉じた記法の世界の文: 67424 件、関係 98 個。束縛の上限は1法則 200000。

## 軸1: 外部の区分の組（law_rule）
- TBox・RBox・式: 41
- TBox・式: 22
- TBox・RBox・式（位置から）: 19
- TBox・RBox: 18
- TBox・RBox（位置から）: 15
- TBox: 15
- 当たる束縛なし: 14
- 式: 10
- RBox・式: 6
- RBox: 6
- TBox（位置から）: 6
- TBox・RBox・式・軸: 4
- ABox・TBox・式・モジュール: 4
- 式・字句: 4
- 式（位置から）: 3
- モジュール: 3
- ABox・TBox・RBox・式・軸・モジュール: 2
- ABox・TBox・RBox・式・モジュール: 2
- TBox・RBox・軸: 2
- TBox・モジュール: 2
- 式・軸（位置から）: 2
- TBox・RBox・式・軸（位置から）: 2
- TBox・RBox・式・字句・軸・モジュール: 1
- 軸（位置から）: 1
- TBox・RBox・式・字句・モジュール: 1
- TBox・RBox・式・モジュール: 1
- RBox（位置から）: 1
- ABox・TBox・RBox・モジュール（位置から）: 1
- ABox・TBox・式: 1
- TBox・RBox・モジュール: 1
- TBox・式（位置から）: 1
- ABox・式・モジュール（位置から）: 1
- ABox・TBox・RBox・式・モジュール（位置から）: 1

## 軸1: 区分ごとの、それを含む法則の数（law_rule。重複して数える）
- ABox: 12
- TBox: 162
- RBox: 124
- 式: 128
- 字句: 6
- 軸: 14
- モジュール: 20

## 軸1: 変数の種類をどこから得たか
- 束縛から: 147
- 位置から（束縛なし）: 66

## 軸3: 形ごとの法則の数（1法則が複数の形に当たる）
- 結合による定義: 95
- 否定の前提: 44
- その他の制約: 35
- 再帰による伝播: 23
- 禁止: 9
- 推移: 6
- 関数性: 6
- 非反射・非対称: 4
- 反対称: 3
- 個数の限定: 3

## 軸3: 理論ごとの法則の数（1法則が複数の理論に当たる。law_given を含む）
- 関係代数（依拠する理論なし）: 95
- 閉世界仮定（層に分けた否定）: 44
- 未分類（要確認）: 35
- 順序の理論: 13
- 否定の制約: 9
- 部分型（上位から受け継ぐ）: 9
- 普遍代数（関係について閉じた集合）: 8
- 一意性（関数的依存）: 6
- 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）: 6
- 基数の制約: 3
- 操作的意味論: 2
- 一意名仮説（UNA）: 1
- フレーム公理: 1
- 一意名仮説（UNA）の一種（仮）: 1

## 全件
| 法則 | 領域 | 軸2 | 軸1 | 変数の要素の種類 | 軸3（形 → 理論） | 束縛の数 | 式 |
|---|---|---|---|---|---|---|---|
| exists_self_same | ontology | 定義の規則 | TBox・RBox・式・軸 | var1: 動詞・名前を付けた限定・基礎の語・概念・軸 | 結合による定義 → 関係代数（依拠する理論なし） | 281 | `exists(var1) → same(var1,var1)` |
| self_same_exists | ontology | 定義の規則 | 当たる束縛なし | var1: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `same(var1,var1) → exists(var1)` |
| part_transitive | ontology | 定義の規則 | 当たる束縛なし | var1: —; var2: —; var3: — | 推移 → 順序の理論 | 0 | `part(var1,var3) ∧ part(var3,var2) → part(var1,var2)` |
| after_transitive | ontology | 定義の規則 | 当たる束縛なし | var1: —; var2: —; var3: — | 推移 → 順序の理論 | 0 | `after(var1,var3) ∧ after(var3,var2) → after(var1,var2)` |
| part_antisymmetric | ontology | 整合性制約 | 当たる束縛なし | var1: —; var2: — | 反対称 → 順序の理論 | 0 | `part(var1,var2) ∧ part(var2,var1) → same(var1,var2)` |
| after_asymmetric | ontology | 整合性制約 | 当たる束縛なし | var1: —; var2: — | 非反射・非対称 → 順序の理論; 禁止 → 否定の制約 | 0 | `after(var1,var2) → ¬after(var2,var1)` |
| depend_end_exists | ontology | 整合性制約 | 当たる束縛なし | var1: —; var2: — | その他の制約 → 未分類（要確認） | 0 | `exists(var1) ∧ depend(var1,var2) → exists(var2)` |
| involve_end_exists | ontology | 整合性制約 | 当たる束縛なし | var1: —; var2: — | その他の制約 → 未分類（要確認） | 0 | `exists(var1) ∧ involve(var1,var2) → exists(var2)` |
| parent_by_extends | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 233 | `extends(var1,var2) → r_parent(var1,var2)` |
| parent_by_is | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 概念; var2: 動詞・概念; var3: 限定の式 | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `mod(var1,var3) ∧ of(var3,ontology.is) ∧ position(var3,from) ∧ with(var3,var2) ∧ ¬neg(var3,true) → r_parent(var1,var2)` |
| ancestor_by_parent | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 233 | `r_parent(var1,var2) → r_ancestor(var1,var2)` |
| ancestor_by_step | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念; var3: 動詞・概念 | 再帰による伝播（道: r_parent） → 部分型（上位から受け継ぐ） | 579 | `r_parent(var1,var3) ∧ r_ancestor(var3,var2) → r_ancestor(var1,var2)` |
| acyclic | syntax | 整合性制約 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 非反射・非対称 → 順序の理論; 禁止 → 否定の制約 | 812 | `r_ancestor(var1,var2) → ¬same(var1,var2)` |
| inherit_from_own | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 42 | `from(var1,var2) → r_end_from(var1,var2)` |
| inherit_from | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念; var3: 動詞; var4: — | 再帰による伝播（道: extends） → 部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 2 | `extends(var1,var3) ∧ r_end_from(var3,var2) ∧ ¬from(var1,var4) → r_end_from(var1,var2)` |
| inherit_to_own | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 43 | `to(var1,var2) → r_end_to(var1,var2)` |
| inherit_to | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念; var3: 動詞; var4: — | 再帰による伝播（道: extends） → 部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 1 | `extends(var1,var3) ∧ r_end_to(var3,var2) ∧ ¬to(var1,var4) → r_end_to(var1,var2)` |
| inherit_new_kind_own | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 10 | `new_kind(var1,var2) → r_end_new_kind(var1,var2)` |
| inherit_new_kind | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 動詞・名前を付けた限定・概念; var2: 概念; var3: 動詞; var4: — | 再帰による伝播（道: extends） → 部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `extends(var1,var3) ∧ r_end_new_kind(var3,var2) ∧ ¬new_kind(var1,var4) → r_end_new_kind(var1,var2)` |
| kind_up_by_parent | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 233 | `r_parent(var1,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_from | syntax | 定義の規則 | TBox・RBox | var1: 概念; var2: 概念; var3: 動詞 | 結合による定義 → 関係代数（依拠する理論なし） | 16 | `form(var1,var3) ∧ position(var1,from) ∧ r_end_from(var3,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_to | syntax | 定義の規則 | TBox・RBox | var1: 概念; var2: 概念; var3: 動詞 | 結合による定義 → 関係代数（依拠する理論なし） | 15 | `form(var1,var3) ∧ position(var1,to) ∧ r_end_to(var3,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_new | syntax | 定義の規則 | TBox・RBox（位置から） | var1: 概念; var2: 概念; var3: 動詞 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `form(var1,var3) ∧ position(var1,new) ∧ r_end_new_kind(var3,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_new_any | syntax | 定義の規則 | TBox・RBox（位置から） | var1: 概念; var3: 動詞; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `form(var1,var3) ∧ position(var1,new) ∧ ¬r_end_new_kind(var3,var4) → r_kind_up(var1,any)` |
| below_self | syntax | 定義の規則 | TBox・RBox・式・軸 | var1: 動詞・名前を付けた限定・基礎の語・概念・軸 | 結合による定義 → 関係代数（依拠する理論なし） | 281 | `exists(var1) → r_below(var1,var1)` |
| below_any | syntax | 定義の規則 | TBox・RBox・式・軸 | var1: 動詞・名前を付けた限定・基礎の語・概念・軸 | 結合による定義 → 関係代数（依拠する理論なし） | 281 | `exists(var1) → r_below(var1,any)` |
| mod_new_no_with | syntax | 整合性制約 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞・概念 | 禁止 → 否定の制約 | 0 | `mod(var1,var2) ∧ position(var2,new) ∧ with(var2,var3) → ¬with(var2,var3)` |
| is_from_with_concept | syntax | 整合性制約 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞・概念 | その他の制約 → 未分類（要確認） | 0 | `mod(var1,var2) ∧ of(var2,ontology.is) ∧ position(var2,from) ∧ with(var2,var3) → r_concept(var3)` |
| two_ends_by_ends | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 44 | `r_end_from(var1,var2) ∧ r_end_to(var1,var3) → r_two_ends(var1)` |
| verb_ref_with_verb_from | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞; var5: 概念 | その他の制約 → 未分類（要確認） | 1 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ with(var2,var4) ∧ r_end_to(var3,var5) ∧ r_below(var5,ontology.verb_ref) → r_two_ends(var4)` |
| verb_ref_with_verb_to | syntax | 整合性制約 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞・概念; var5: 概念 | その他の制約 → 未分類（要確認） | 0 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ with(var2,var4) ∧ r_end_from(var3,var5) ∧ r_below(var5,ontology.verb_ref) → r_two_ends(var4)` |
| overlap_down | syntax | 定義の規則 | ABox・TBox・RBox・式・軸・モジュール | var1: 位置・個体・動詞・名前を付けた限定・基礎の語・概念・法則・軸・領域; var2: 動詞・名前を付けた限定・基礎の語・概念・軸 | 結合による定義 → 関係代数（依拠する理論なし） | 4408 | `r_below(var1,var2) → r_overlap(var1,var2)` |
| overlap_up | syntax | 定義の規則 | ABox・TBox・RBox・式・軸・モジュール | var1: 動詞・名前を付けた限定・基礎の語・概念・軸; var2: 位置・個体・動詞・名前を付けた限定・基礎の語・概念・法則・軸・領域 | 結合による定義 → 関係代数（依拠する理論なし） | 4408 | `r_below(var2,var1) → r_overlap(var1,var2)` |
| below_by_is | syntax | 定義の規則 | ABox・TBox・式・モジュール | var1: 位置・個体・法則・領域; var2: 概念; var3: 概念 | 再帰による伝播（道: is） → 普遍代数（関係について閉じた集合） | 2831 | `is(var1,var3) ∧ r_below(var3,var2) → r_below(var1,var2)` |
| mod_fits_from | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念; var5: 概念 | その他の制約 → 未分類（要確認） | 114 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ extends(var1,var4) ∧ r_end_from(var3,var5) → r_overlap(var4,var5)` |
| mod_fits_to | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念; var5: 概念 | その他の制約 → 未分類（要確認） | 38 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ extends(var1,var4) ∧ r_end_to(var3,var5) → r_overlap(var4,var5)` |
| mod_with_fits_from | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞・概念; var5: 概念 | その他の制約 → 未分類（要確認） | 95 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ with(var2,var4) ∧ r_end_to(var3,var5) ∧ ¬r_below(var5,ontology.kind) → r_overlap(var4,var5)` |
| mod_with_fits_to | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞・概念; var5: 概念 | その他の制約 → 未分類（要確認） | 26 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ with(var2,var4) ∧ r_end_from(var3,var5) ∧ ¬r_below(var5,ontology.kind) → r_overlap(var4,var5)` |
| named_by_domain | syntax | 定義の規則 | ABox・TBox・RBox・式・モジュール | var1: 位置・個体・動詞・名前を付けた限定・基礎の語・概念・法則・領域; var2: 領域 | 結合による定義 → 関係代数（依拠する理論なし） | 586 | `domain(var1,var2) → r_named(var1,var1)` |
| named_any | syntax | 定義の規則 | 式 | var1: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `with(var1,any) → r_named(any,any)` |
| mod_with_named | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞・概念 | その他の制約 → 未分類（要確認） | 122 | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) → r_named(var4,var4)` |
| one_spelling | syntax | 整合性制約 | TBox・RBox・式・字句・軸・モジュール | var1: その他の文字列・綴り; var2: その他の文字列・動詞・名前を付けた限定・概念・法則・真偽値・軸・領域; var3: その他の文字列・動詞・名前を付けた限定・概念・法則・真偽値・軸・領域 | 関数性 → 一意性（関数的依存） | 507 | `r_written(var1,var2) ∧ r_written(var1,var3) → same(var2,var3)` |
| below_by_step | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念; var3: 動詞・概念 | 再帰による伝播（道: r_kind_up） → 普遍代数（関係について閉じた集合） | 1280 | `r_kind_up(var1,var3) ∧ r_below(var3,var2) → r_below(var1,var2)` |
| narrow_from | syntax | 整合性制約 | TBox・RBox | var1: 動詞; var2: 概念; var3: 動詞; var4: 概念; var5: 概念 | その他の制約 → 未分類（要確認） | 12 | `from(var1,var2) ∧ extends(var1,var3) ∧ r_end_from(var3,var4) ∧ r_end_to(var3,var5) → r_below(var2,var4)` |
| narrow_to | syntax | 整合性制約 | TBox・RBox | var1: 動詞; var2: 動詞・概念; var3: 動詞; var4: 概念; var5: 概念 | その他の制約 → 未分類（要確認） | 13 | `to(var1,var2) ∧ extends(var1,var3) ∧ r_end_to(var3,var4) ∧ r_end_from(var3,var5) → r_below(var2,var4)` |
| limit_by_mod | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 154 | `mod(var1,var2) → r_limit(var1,var2)` |
| limit_by_val | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 値の式 | 結合による定義 → 関係代数（依拠する理論なし） | 3 | `val(var1,var2) → r_limit(var1,var2)` |
| limit_by_cmp | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 値の式 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `cmp(var1,var2) → r_limit(var1,var2)` |
| single | syntax | 整合性制約 | TBox・式 | var1: 概念; var2: 値の式・限定の式; var3: 値の式・限定の式 | 関数性 → 一意性（関数的依存） | 158 | `r_limit(var1,var2) ∧ r_limit(var1,var3) → same(var2,var3)` |
| own_by_limit | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 値の式・限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 158 | `r_limit(var1,var2) → r_own(var1,var2)` |
| own_by_from | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 42 | `from(var1,var2) → r_own(var1,var2)` |
| own_by_to | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 43 | `to(var1,var2) → r_own(var1,var2)` |
| own_by_new_kind | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 10 | `new_kind(var1,var2) → r_own(var1,var2)` |
| own_by_axis | syntax | 定義の規則 | 軸（位置から） | var1: —; var2: 軸 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `axis(var1,var2) ∧ exists(var1) → r_own(var1,var2)` |
| acc_own | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・概念; var2: 値の式・動詞・概念・限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 224 | `r_own(var1,var2) → r_acc(var1,var2)` |
| acc_ancestor | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 値の式・概念・限定の式; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 592 | `r_ancestor(var1,var3) ∧ r_own(var3,var2) → r_acc(var1,var2)` |
| adds | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・概念; var2: 値の式・動詞・概念・限定の式; var3: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 220 | `r_parent(var1,var3) ∧ r_own(var1,var2) ∧ ¬r_has(var3,var2) → r_adds(var1,var3)` |
| concept_kind | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念; var3: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 157 | `extends(var1,var2) ∧ ¬of(var1,var3) ∧ ¬form(var1,var3) ∧ ¬holds(var1,var3) ∧ ¬pre(var1,var3) ∧ ¬r_verb(var1) → r_concept(var1)` |
| root_kind | syntax | 定義の規則 | TBox・RBox・軸 | var1: 基礎の語・概念・軸; var2: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 16 | `exists(var1) ∧ ¬extends(var1,var2) ∧ ¬form(var1,var2) ∧ ¬of(var1,var2) ∧ ¬holds(var1,var2) ∧ ¬pre(var1,var2) ∧ ¬same(var1,any) → r_root(var1)` |
| verb_by_holds | syntax | 定義の規則 | RBox・式 | var1: 動詞; var2: 番号 | 結合による定義 → 関係代数（依拠する理論なし） | 32 | `holds(var1,var2) → r_verb(var1)` |
| verb_by_pre | syntax | 定義の規則 | RBox・式 | var1: 動詞; var2: 番号 | 結合による定義 → 関係代数（依拠する理論なし） | 17 | `pre(var1,var2) → r_verb(var1)` |
| verb_inherit | syntax | 定義の規則 | RBox | var1: 動詞; var2: 動詞 | 再帰による伝播（道: r_parent） → 部分型（上位から受け継ぐ） | 14 | `r_parent(var1,var2) ∧ r_verb(var2) → r_verb(var1)` |
| placed_root | syntax | 定義の規則 | TBox・RBox・軸 | var1: 基礎の語・概念・軸 | 結合による定義 → 関係代数（依拠する理論なし） | 16 | `r_root(var1) → r_placed(var1)` |
| placed_by_mod_from | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念 | 再帰による伝播（道: mod, of, position, r_end_from） → 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 106 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ ¬neg(var2,true) ∧ r_end_from(var3,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_to | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念 | 再帰による伝播（道: mod, of, position, r_end_to） → 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 31 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ ¬neg(var2,true) ∧ r_end_to(var3,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_new | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念 | 再帰による伝播（道: mod, of, position, r_end_new_kind） → 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 1 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,new) ∧ ¬neg(var2,true) ∧ r_end_new_kind(var3,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_up_from | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念; var5: 動詞 | 再帰による伝播（道: mod, of, position, r_ancestor, r_end_from） → 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 6 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ ¬neg(var2,true) ∧ r_ancestor(var3,var5) ∧ r_end_from(var5,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_up_to | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念; var5: 動詞 | 再帰による伝播（道: mod, of, position, r_ancestor, r_end_to） → 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ ¬neg(var2,true) ∧ r_ancestor(var3,var5) ∧ r_end_to(var5,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_up_new | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞; var4: 概念; var5: 動詞 | 再帰による伝播（道: mod, of, position, r_ancestor, r_end_new_kind） → 普遍代数（関係について閉じた集合）・部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,new) ∧ ¬neg(var2,true) ∧ r_ancestor(var3,var5) ∧ r_end_new_kind(var5,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_form | syntax | 定義の規則 | TBox・RBox | var1: 概念; var2: 動詞; var3: 概念 | 再帰による伝播（道: form, r_kind_up） → 普遍代数（関係について閉じた集合）; 否定の前提 → 閉世界仮定（層に分けた否定） | 28 | `form(var1,var2) ∧ r_kind_up(var1,var3) ∧ ¬r_parent(var1,var3) ∧ r_placed(var3) → r_placed(var1)` |
| placed_by_parent | syntax | 定義の規則 | TBox・式 | var1: 名前を付けた限定・概念; var2: 概念 | 再帰による伝播（道: r_parent） → 部分型（上位から受け継ぐ）; 否定の前提 → 閉世界仮定（層に分けた否定） | 186 | `r_parent(var1,var2) ∧ r_placed(var2) ∧ ¬r_root(var2) → r_placed(var1)` |
| placed_deduced | syntax | 整合性制約 | TBox | var1: 概念 | その他の制約 → 未分類（要確認） | 157 | `r_concept(var1) ∧ ¬r_verb(var1) → r_placed(var1)` |
| monotone | syntax | 整合性制約 | TBox | var1: 概念; var2: 概念 | その他の制約 → 未分類（要確認） | 147 | `r_parent(var1,var2) ∧ r_concept(var1) ∧ r_concept(var2) → r_adds(var1,var2)` |
| parents_unordered | syntax | 整合性制約 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念; var3: 動詞・概念 | 禁止 → 否定の制約 | 233 | `r_parent(var1,var2) ∧ r_parent(var1,var3) → ¬r_ancestor(var2,var3)` |
| sees | syntax | 定義の規則 | TBox・モジュール | var1: 概念; var2: 概念; var3: 領域; var4: 領域 | 結合による定義 → 関係代数（依拠する理論なし） | 2580 | `r_near(var1,var2) ∧ domain(var1,var3) ∧ domain(var2,var4) ∧ r_visible(var3,var4) → r_candidate(var1,var2)` |
| sibling | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念; var3: 概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 886 | `r_parent(var1,var3) ∧ r_parent(var2,var3) ∧ r_concept(var1) ∧ r_concept(var2) ∧ ¬same(var1,var2) → r_pair(var1,var2)` |
| lacks | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 概念; var3: 値の式・限定の式 | 否定の前提 → 閉世界仮定（層に分けた否定） | 10464 | `r_pair(var1,var2) ∧ r_acc(var2,var3) ∧ ¬r_has(var1,var3) → r_lacks(var1,var2)` |
| pair_near | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 3292 | `r_near(var1,var2) → r_pair(var1,var2)` |
| pair_back | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 3292 | `r_near(var2,var1) → r_pair(var1,var2)` |
| mod_lacks_with | syntax | 定義の規則 | TBox・RBox・式 | var1: 名前を付けた限定・限定の式; var2: 名前を付けた限定・限定の式; var3: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 4031 | `r_same_slot(var1,var2) ∧ with(var2,var3) ∧ ¬with(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_neg | syntax | 定義の規則 | 式 | var1: 名前を付けた限定・限定の式; var2: 名前を付けた限定・限定の式; var3: 真偽値 | 否定の前提 → 閉世界仮定（層に分けた否定） | 93 | `r_same_slot(var1,var2) ∧ neg(var2,var3) ∧ ¬neg(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_quant | syntax | 定義の規則 | 式・字句 | var1: 名前を付けた限定・限定の式; var2: 限定の式; var3: その他の文字列 | 否定の前提 → 閉世界仮定（層に分けた否定） | 61 | `r_same_slot(var1,var2) ∧ quant(var2,var3) ∧ ¬quant(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_at | syntax | 定義の規則 | 式・字句 | var1: 名前を付けた限定・限定の式; var2: 限定の式; var3: その他の文字列 | 否定の前提 → 閉世界仮定（層に分けた否定） | 518 | `r_same_slot(var1,var2) ∧ at(var2,var3) ∧ ¬at(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_extends | syntax | 定義の規則 | TBox・式 | var1: 限定の式; var2: 名前を付けた限定; var3: 概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 791 | `r_same_slot(var1,var2) ∧ extends(var2,var3) ∧ ¬extends(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_mod | syntax | 定義の規則 | 式（位置から） | var1: 名前を付けた限定・限定の式; var2: —; var3: 限定の式 | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `r_same_slot(var1,var2) ∧ mod(var2,var3) ∧ ¬mod(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_differ_left | syntax | 定義の規則 | 式 | var1: 名前を付けた限定・限定の式; var2: 名前を付けた限定・限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 4172 | `r_mod_lacks(var1,var2) → r_mod_differ(var1,var2)` |
| mod_differ_right | syntax | 定義の規則 | 式 | var1: 名前を付けた限定・限定の式; var2: 名前を付けた限定・限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 4172 | `r_mod_lacks(var2,var1) → r_mod_differ(var1,var2)` |
| one_mod | syntax | 整合性制約 | 式 | var1: 名前を付けた限定; var2: 名前を付けた限定 | その他の制約 → 未分類（要確認） | 250 | `r_same_slot(var1,var2) ∧ exists(var1) ∧ exists(var2) ∧ ¬same(var1,var2) → r_mod_differ(var1,var2)` |
| one_form | syntax | 整合性制約 | TBox・RBox・式 | var1: 概念; var2: 概念; var3: 動詞; var4: 位置 | 関数性 → 一意性（関数的依存） | 31 | `form(var1,var3) ∧ form(var2,var3) ∧ position(var1,var4) ∧ position(var2,var4) → same(var1,var2)` |
| differ_left | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 5635 | `r_lacks(var1,var2) → r_differ(var1,var2)` |
| differ_right | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 5635 | `r_lacks(var2,var1) → r_differ(var1,var2)` |
| one_name | syntax | 整合性制約 | TBox | var1: 概念; var2: 概念 | その他の制約 → 未分類（要確認） | 5698 | `r_pair(var1,var2) → r_differ(var1,var2)` |
| one_structure | syntax | 整合性制約 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・名前を付けた限定・概念; var3: 式の類 | 関数性 → 一意性（関数的依存） | 267 | `sig_class(var1,var3) ∧ sig_class(var2,var3) → same(var1,var2)` |
| specific_candidate | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 概念; var3: 概念; var4: 値の式・限定の式 | 否定の前提 → 閉世界仮定（層に分けた否定） | 3292 | `r_parent(var1,var3) ∧ r_ancestor(var2,var3) ∧ r_concept(var1) ∧ r_concept(var2) ∧ r_own(var2,var4) ∧ ¬same(var1,var2) ∧ ¬r_ancestor(var1,var2) ∧ ¬r_ancestor(var2,var1) → r_near(var1,var2)` |
| qualified_by_neg | syntax | 定義の規則 | 式 | var1: 名前を付けた限定・限定の式; var2: 真偽値 | 結合による定義 → 関係代数（依拠する理論なし） | 11 | `neg(var1,var2) → r_qualified(var1)` |
| qualified_by_quant | syntax | 定義の規則 | 式・字句 | var1: 限定の式; var2: その他の文字列 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `quant(var1,var2) → r_qualified(var1)` |
| qualified_by_at | syntax | 定義の規則 | 式・字句 | var1: 限定の式; var2: その他の文字列 | 結合による定義 → 関係代数（依拠する理論なし） | 13 | `at(var1,var2) → r_qualified(var1)` |
| same_slot | syntax | 定義の規則 | RBox・式 | var1: 名前を付けた限定・限定の式; var2: 名前を付けた限定・限定の式; var3: 動詞; var4: 位置 | 結合による定義 → 関係代数（依拠する理論なし） | 4454 | `of(var1,var3) ∧ of(var2,var3) ∧ position(var1,var4) ∧ position(var2,var4) → r_same_slot(var1,var2)` |
| entail_by_axis | syntax | 定義の規則 | 式・軸（位置から） | var1: —; var2: 軸; var3: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `axis(var3,var1) ∧ axis(var1,var2) → r_entail(var1,var2)` |
| entail_by_axis_step | syntax | 定義の規則 | 式・軸（位置から） | var1: 名前を付けた限定・限定の式; var2: 限定の式; var3: 軸 | 再帰による伝播（道: axis） → 普遍代数（関係について閉じた集合） | 0 | `r_entail(var1,var2) ∧ axis(var2,var3) → r_entail(var1,var3)` |
| at_axis | syntax | 整合性制約 | TBox・RBox・式（位置から） | var1: 限定の式; var2: 動詞・概念; var3: —; var4: 名前を付けた限定・限定の式 | その他の制約 → 未分類（要確認） | 0 | `with(var1,var2) ∧ axis(var1,var3) ∧ r_entail(var3,var4) ∧ r_has(var2,var4) → r_has(var2,var3)` |
| deep_end | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 限定の式; var3: 概念; var4: — | 個数の限定 → 基数の制約 | 82 | `r_own(var1,var2) ∧ with(var2,var3) ∧ exists(var3) ∧ r_ancestor(var3,var4)[at={'count': {'gt': 2}}] → r_deep_end(var1)` |
| shallow_ends | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 40 | `r_own(var1,var2) ∧ with(var2,var3) ∧ exists(var3) ∧ ¬r_deep_end(var1) → r_shallow(var1)` |
| deep_end_ind | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 動詞・概念; var2: 限定の式; var3: 動詞・概念; var4: — | 個数の限定 → 基数の制約 | 0 | `r_own(var1,var2) ∧ with(var2,var3) ∧ r_ind_kind(var3,var4)[at={'count': {'gt': 2}}] → r_deep_end(var1)` |
| shallow_ends_ind | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 動詞・概念; var2: 限定の式; var3: —; var4: 概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `r_own(var1,var2) ∧ with(var2,var3) ∧ r_ind_kind(var3,var4) ∧ ¬r_deep_end(var1) → r_shallow(var1)` |
| above_by_ancestor | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 812 | `r_ancestor(var1,var2) → above(var1,var2)` |
| above_by_fact | syntax | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,ontology.v_above) ∧ from(var1,var2) ∧ to(var1,var3) → above(var2,var3)` |
| above_is_ancestor | syntax | 整合性制約 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | その他の制約 → 未分類（要確認） | 812 | `above(var1,var2) → r_ancestor(var1,var2)` |
| above_asymmetric | syntax | 整合性制約 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 非反射・非対称 → 順序の理論; 禁止 → 否定の制約 | 812 | `above(var1,var2) → ¬above(var2,var1)` |
| above_transitive | syntax | 整合性制約 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念; var3: 動詞・概念 | 推移 → 順序の理論 | 1365 | `above(var1,var2) ∧ above(var2,var3) → above(var1,var3)` |
| has_by_depth | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 限定の式; var3: — | 個数の限定 → 基数の制約 | 170 | `of(var2,ontology.v_above) ∧ position(var2,from) ∧ at(var2,count:
  gt: 2) ∧ exists(var1) ∧ above(var1,var3)[at={'count': {'gt': 2}}] → r_has(var1,var2)` |
| entail_by_with | syntax | 定義の規則 | TBox・RBox・式 | var1: 名前を付けた限定・限定の式; var2: 名前を付けた限定・限定の式; var3: 動詞・概念; var4: 概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 61 | `r_same_slot(var1,var2) ∧ with(var1,var3) ∧ with(var2,var4) ∧ r_ancestor(var3,var4) ∧ ¬r_qualified(var1) ∧ ¬r_qualified(var2) → r_entail(var1,var2)` |
| has_by_acc | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 値の式・動詞・概念・限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 812 | `r_acc(var1,var2) → r_has(var1,var2)` |
| has_by_entail | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 名前を付けた限定・限定の式; var3: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 186 | `r_acc(var1,var3) ∧ r_entail(var3,var2) → r_has(var1,var2)` |
| specific_missing | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 概念; var3: 値の式・限定の式 | 否定の前提 → 閉世界仮定（層に分けた否定） | 5704 | `r_candidate(var1,var2) ∧ r_acc(var2,var3) ∧ ¬r_acc(var1,var3) → r_missing(var1,var2)` |
| specific | syntax | 整合性制約 | TBox | var1: 概念; var2: 概念 | その他の制約 → 未分類（要確認） | 2580 | `r_candidate(var1,var2) → r_missing(var1,var2)` |
| unique_in_domain | syntax | 整合性制約 | TBox・RBox・式・字句・モジュール | var1: 動詞・名前を付けた限定・概念; var2: 動詞・名前を付けた限定・概念; var3: その他の文字列; var4: 領域 | 関数性 → 一意性（関数的依存） | 267 | `display(var1,var3) ∧ display(var2,var3) ∧ domain(var1,var4) ∧ domain(var2,var4) → same(var1,var2)` |
| visible_self | syntax | 定義の規則 | ABox・TBox・RBox・式・モジュール | var1: 位置・個体・動詞・名前を付けた限定・基礎の語・概念・法則・領域; var3: 領域 | 結合による定義 → 関係代数（依拠する理論なし） | 586 | `domain(var1,var3) → r_visible(var3,var3)` |
| visible_use | syntax | 定義の規則 | モジュール | var1: 領域; var2: 領域 | 結合による定義 → 関係代数（依拠する理論なし） | 8 | `v_use(var1,var2) → r_visible(var1,var2)` |
| visible_trans | syntax | 定義の規則 | モジュール | var1: 領域; var2: 領域; var3: 領域 | 推移 → 順序の理論 | 55 | `r_visible(var1,var2) ∧ r_visible(var2,var3) → r_visible(var1,var3)` |
| layered | syntax | 整合性制約 | TBox・RBox・式・モジュール | var1: 動詞・名前を付けた限定・概念; var2: 動詞・基礎の語・概念; var3: 領域; var4: 領域 | その他の制約 → 未分類（要確認） | 708 | `refer(var1,var2) ∧ domain(var1,var3) ∧ domain(var2,var4) → r_visible(var3,var4)` |
| truth_two | syntax | 整合性制約 | 当たる束縛なし |  | その他の制約 → 未分類（要確認） | 1 | `exists(truth) → value(truth,true) ∧ value(truth,false)` |
| truth_only | syntax | 整合性制約 | 式 | var1: 真偽値 | その他の制約 → 未分類（要確認） | 1 | `value(truth,var1) ∧ ¬same(var1,true) → same(var1,false)` |
| named_content | syntax | 定義の規則 | 式 | var1: 名前を付けた限定; var2: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 32 | `mod_content(var1,var2) → r_named_content(var2)` |
| named_mod_use | syntax | 整合性制約 | TBox・式 | var1: 概念; var2: 限定の式; var3: 名前を付けた限定 | その他の制約 → 未分類（要確認） | 50 | `mod(var1,var2) ∧ mod_content(var3,var2) → mod_by_name(var1,var2)` |
| named_mod_share | syntax | 整合性制約 | TBox・式 | var1: 概念; var2: 限定の式; var3: 概念 | その他の制約 → 未分類（要確認） | 48 | `mod(var1,var2) ∧ mod(var3,var2) ∧ ¬same(var1,var3) → r_named_content(var2)` |
| vpart_ft | syntax | 定義の規則 | RBox | var1: 動詞の部分; var2: 動詞; var3: 動詞の部分; var4: 動詞の部分 | 結合による定義 → 関係代数（依拠する理論なし） | 2 | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,from) ∧ part_to(var1,var4) ∧ position(var4,to) → r_vpart_ft(var2)` |
| vpart_tf | syntax | 定義の規則 | RBox（位置から） | var1: 動詞の部分; var2: 動詞; var3: 動詞の部分; var4: 動詞の部分 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,to) ∧ part_to(var1,var4) ∧ position(var4,from) → r_vpart_tf(var2)` |
| vpart_fn | syntax | 定義の規則 | RBox | var1: 動詞の部分; var2: 動詞; var3: 動詞の部分; var4: 動詞の部分 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,from) ∧ part_to(var1,var4) ∧ position(var4,new) → r_vpart_fn(var2)` |
| vpart_tn | syntax | 定義の規則 | RBox | var1: 動詞の部分; var2: 動詞; var3: 動詞の部分; var4: 動詞の部分 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,to) ∧ part_to(var1,var4) ∧ position(var4,new) → r_vpart_tn(var2)` |
| vpart_nf | syntax | 定義の規則 | RBox | var1: 動詞の部分; var2: 動詞; var3: 動詞の部分; var4: 動詞の部分 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,new) ∧ part_to(var1,var4) ∧ position(var4,from) → r_vpart_nf(var2)` |
| vpart_nt | syntax | 定義の規則 | RBox | var1: 動詞の部分; var2: 動詞; var3: 動詞の部分; var4: 動詞の部分 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,new) ∧ part_to(var1,var4) ∧ position(var4,to) → r_vpart_nt(var2)` |
| role_part_from | syntax | 定義の規則 | RBox・式 | var1: 名前を付けた限定・限定の式; var2: 動詞; var3: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 14 | `of(var1,var2) ∧ position(var1,from) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_ft(var2) → r_t_part(var1)` |
| role_part_to | syntax | 定義の規則 | 式（位置から） | var1: 名前を付けた限定・限定の式; var2: —; var3: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `of(var1,var2) ∧ position(var1,to) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_tf(var2) → r_t_part(var1)` |
| role_part_from_new | syntax | 定義の規則 | TBox・RBox・式 | var1: 限定の式; var2: 動詞; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `of(var1,var2) ∧ position(var1,from) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_fn(var2) → r_t_part(var1)` |
| role_part_to_new | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 名前を付けた限定・限定の式; var2: 動詞; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,var2) ∧ position(var1,to) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_tn(var2) → r_t_part(var1)` |
| role_whole_from | syntax | 定義の規則 | 式（位置から） | var1: 名前を付けた限定・限定の式; var2: —; var3: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `of(var1,var2) ∧ position(var1,from) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_tf(var2) → r_t_whole(var1)` |
| role_whole_to | syntax | 定義の規則 | RBox・式 | var1: 限定の式; var2: 動詞; var3: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 19 | `of(var1,var2) ∧ position(var1,to) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_ft(var2) → r_t_whole(var1)` |
| role_whole_from_new | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 名前を付けた限定・限定の式; var2: 動詞; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,var2) ∧ position(var1,from) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_nf(var2) → r_t_whole(var1)` |
| role_whole_to_new | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: 名前を付けた限定・限定の式; var2: 動詞; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,var2) ∧ position(var1,to) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_nt(var2) → r_t_whole(var1)` |
| mod_part | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 限定の式; var3: 概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 11 | `mod(var1,var2) ∧ with(var2,var3) ∧ ¬neg(var2,true) ∧ r_t_part(var2) → r_mod_part(var1,var3)` |
| mod_whole | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 17 | `mod(var1,var2) ∧ with(var2,var3) ∧ ¬neg(var2,true) ∧ r_t_whole(var2) → r_mod_whole(var1,var3)` |
| mod_part_up_own | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 11 | `r_mod_part(var1,var2) → r_mod_part_up(var1,var2)` |
| mod_part_up_step | syntax | 定義の規則 | TBox | var1: 概念; var2: 概念; var3: 概念 | 再帰による伝播（道: r_parent） → 部分型（上位から受け継ぐ） | 52 | `r_parent(var1,var3) ∧ r_mod_part_up(var3,var2) → r_mod_part_up(var1,var2)` |
| mod_whole_up_own | syntax | 定義の規則 | TBox・RBox | var1: 概念; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 17 | `r_mod_whole(var1,var2) → r_mod_whole_up(var1,var2)` |
| mod_whole_up_step | syntax | 定義の規則 | TBox・RBox | var1: 概念; var2: 動詞・概念; var3: 概念 | 再帰による伝播（道: r_parent） → 部分型（上位から受け継ぐ） | 42 | `r_parent(var1,var3) ∧ r_mod_whole_up(var3,var2) → r_mod_whole_up(var1,var2)` |
| kind_is | syntax | 定義の規則 | ABox・TBox・式・モジュール | var1: 位置・個体・法則・領域; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 311 | `is(var1,var2) → r_kind(var1,var2)` |
| kind_self | syntax | 定義の規則 | TBox・RBox・式・軸 | var1: 動詞・名前を付けた限定・基礎の語・概念・軸 | 結合による定義 → 関係代数（依拠する理論なし） | 281 | `exists(var1) → r_kind(var1,var1)` |
| part_fact | syntax | 定義の規則 | ABox・TBox・RBox・モジュール（位置から） | var1: 事実の行; var2: 動詞; var3: 法則・領域; var4: 概念・領域 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `fact_verb(var1,var2) ∧ r_vpart_ft(var2) ∧ fact_from(var1,var3) ∧ fact_to(var1,var4) → r_part_fact(var3,var4)` |
| kmp | syntax | 定義の規則 | ABox・TBox・式 | var1: 位置・個体・概念; var2: 概念; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 149 | `r_kind(var1,var2) ∧ r_mod_part_up(var2,var3) → r_kmp(var1,var3)` |
| kmw | syntax | 定義の規則 | TBox・RBox・モジュール | var1: 概念・法則・領域; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 291 | `r_kind(var1,var2) ∧ r_mod_whole_up(var2,var3) → r_kmw(var1,var3)` |
| part_dir_part | syntax | 整合性制約 | TBox・RBox・式・軸（位置から） | var1: —; var2: —; var3: 概念; var4: 動詞・名前を付けた限定・基礎の語・概念・軸 | 禁止 → 否定の制約 | 0 | `r_part_fact(var1,var2) ∧ r_kmp(var2,var3) ∧ r_kind(var1,var4) → ¬r_below(var4,var3)` |
| part_dir_whole | syntax | 整合性制約 | TBox・RBox・式・軸（位置から） | var1: —; var2: —; var3: 動詞・概念; var4: 動詞・名前を付けた限定・基礎の語・概念・軸 | 禁止 → 否定の制約 | 0 | `r_part_fact(var1,var2) ∧ r_kmw(var1,var3) ∧ r_kind(var2,var4) → ¬r_below(var4,var3)` |
| role_any_part | syntax | 定義の規則 | 式 | var1: 名前を付けた限定・限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 15 | `r_t_part(var1) → r_t_role(var1)` |
| role_any_whole | syntax | 定義の規則 | 式 | var1: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 19 | `r_t_whole(var1) → r_t_role(var1)` |
| isverb | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 44 | `r_end_from(var1,var2) ∧ r_end_to(var1,var3) → r_isverb(var1)` |
| world_unique | syntax | 整合性制約 | TBox・モジュール | var1: 領域; var2: 概念; var3: 概念 | 関数性 → 一意性（関数的依存） | 5 | `presume(var1,var2) ∧ presume(var1,var3) → same(var2,var3)` |
| world_rule | syntax | 整合性制約 | モジュール | var1: 法則; var2: 領域 | その他の制約 → 未分類（要確認） | 54 | `assume_neg(var1,true) ∧ law_domain(var1,var2) → presume(var2,syntax.closed_world)` |
| def_by_extends | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・名前を付けた限定・概念; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 233 | `extends(var1,var2) ∧ exists(var2) → r_def_edge(var1,var2)` |
| def_by_with | syntax | 定義の規則 | TBox・RBox・式 | var1: 名前を付けた限定; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 24 | `with(var1,var2) ∧ exists(var1) ∧ exists(var2) → r_def_edge(var1,var2)` |
| def_by_mod | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 動詞・概念; var3: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 122 | `mod(var1,var3) ∧ with(var3,var2) ∧ exists(var2) → r_def_edge(var1,var2)` |
| def_neg_with | syntax | 定義の規則 | TBox・式 | var1: 名前を付けた限定; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 1 | `with(var1,var2) ∧ neg(var1,true) ∧ exists(var1) ∧ exists(var2) → r_def_neg(var1,var2)` |
| def_neg_mod | syntax | 定義の規則 | TBox・式 | var1: 概念; var2: 概念; var3: 限定の式 | 結合による定義 → 関係代数（依拠する理論なし） | 3 | `mod(var1,var3) ∧ with(var3,var2) ∧ neg(var3,true) ∧ exists(var2) → r_def_neg(var1,var2)` |
| def_back_start | syntax | 定義の規則 | TBox・式 | var1: 名前を付けた限定・概念; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 4 | `r_def_neg(var1,var2) → r_def_back(var2,var1)` |
| def_back_step | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・概念; var2: 名前を付けた限定・概念; var3: 動詞・概念 | 再帰による伝播（道: r_def_edge） → 部分型（上位から受け継ぐ） | 138 | `r_def_back(var1,var2) ∧ r_def_edge(var1,var3) → r_def_back(var3,var2)` |
| stratified_rule | syntax | 整合性制約 | TBox・式 | var1: 名前を付けた限定・概念; var2: 概念 | 非反射・非対称 → 順序の理論; 禁止 → 否定の制約 | 4 | `r_def_neg(var1,var2) → ¬r_def_back(var1,var1)` |
| collection_level | syntax | 整合性制約 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念 | 禁止 → 否定の制約 | 0 | `of(var1,syntax.v_collect) ∧ to(var1,var2) → ¬r_ancestor(var2,syntax.kind_collection) ∧ ¬same(var2,syntax.kind_collection)` |
| in_by_collect | syntax | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,syntax.v_collect) ∧ from(var1,var2) ∧ to(var1,var3) → r_in(var3,var2)` |
| in_inherit | syntax | 定義の規則 | TBox・RBox・式（位置から） | var1: —; var2: —; var3: 動詞・名前を付けた限定・概念 | 再帰による伝播（道: r_ancestor） → 普遍代数（関係について閉じた集合） | 0 | `r_in(var1,var2) ∧ r_ancestor(var3,var1) → r_in(var3,var2)` |
| ind_kind_self | syntax | 定義の規則 | ABox・TBox・式・モジュール | var1: 位置・個体・法則・領域; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 311 | `is(var1,var2) → r_ind_kind(var1,var2)` |
| ind_kind_step | syntax | 定義の規則 | ABox・TBox・式・モジュール | var1: 位置・個体・法則・領域; var2: 概念; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 1898 | `is(var1,var3) ∧ r_ancestor(var3,var2) → r_ind_kind(var1,var2)` |
| ternary_verb | syntax | 定義の規則 | TBox・RBox | var1: 動詞; var2: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 10 | `r_end_new_kind(var1,var2) → r_ternary(var1)` |
| op_of_self | syntax | 定義の規則 | RBox・式 | var1: 名前を付けた限定・限定の式; var2: 動詞 | 結合による定義 → 関係代数（依拠する理論なし） | 164 | `of(var1,var2) → r_op_of(var1,var2)` |
| op_of_up | syntax | 定義の規則 | TBox・RBox・式 | var1: 名前を付けた限定・限定の式; var2: 動詞・概念; var3: 動詞 | 結合による定義 → 関係代数（依拠する理論なし） | 188 | `of(var1,var3) ∧ r_ancestor(var3,var2) → r_op_of(var1,var2)` |
| collected_kind | syntax | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,syntax.v_collect) ∧ to(var1,var2) → r_collected(var2)` |
| defined_by_fact_from | syntax | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念; var3: 概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `r_op_of(var1,var2) ∧ from(var1,var3) → r_defined(var3,var2)` |
| defined_by_fact_to | syntax | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `r_op_of(var1,var2) ∧ to(var1,var3) → r_defined(var3,var2)` |
| defined_by_fact_new | syntax | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念; var3: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `r_op_of(var1,var2) ∧ new(var1,var3) → r_defined(var3,var2)` |
| defined_by_mod | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 119 | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,true) → r_defined(var1,var3)` |
| defined_by_mod_with | syntax | 定義の規則 | TBox・RBox・式 | var1: 概念; var2: 限定の式; var3: 動詞; var4: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 119 | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,true) → r_defined(var4,var3)` |
| defined_inherit | syntax | 定義の規則 | TBox・RBox・式 | var1: 動詞・概念; var2: 動詞; var3: 動詞・名前を付けた限定・概念 | 再帰による伝播（道: r_ancestor） → 普遍代数（関係について閉じた集合） | 752 | `r_defined(var1,var2) ∧ r_ancestor(var3,var1) → r_defined(var3,var2)` |
| kpart_by_mod_from | std | 定義の規則 | TBox・式 | var1: 概念; var2: 限定の式; var3: 概念; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 10 | `mod(var1,var2) ∧ of(var2,ontology.v_compose) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var1,var3)` |
| kpart_by_mod_to | std | 定義の規則 | TBox・式 | var1: 概念; var2: 限定の式; var3: 概念; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 12 | `mod(var1,var2) ∧ of(var2,ontology.v_compose) ∧ position(var2,to) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var3,var1)` |
| kpart_by_sum_part | std | 定義の規則 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞・概念; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `mod(var1,var2) ∧ of(var2,std.v_sum) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var1,var3)` |
| kpart_by_sum_whole | std | 定義の規則 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞・概念; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `mod(var1,var2) ∧ of(var2,std.v_sum) ∧ position(var2,new) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var3,var1)` |
| kdep_by_mod | std | 定義の規則 | TBox・式 | var1: 概念; var2: 限定の式; var3: 概念; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 8 | `mod(var1,var2) ∧ of(var2,ontology.v_depend) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kdep(var1,var3)` |
| kdep_by_sum | std | 定義の規則 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: 動詞・概念; var4: — | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `mod(var1,var2) ∧ of(var2,std.v_sum) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kdep(var3,var1)` |
| kpart_by_sum_fact_from | std | 定義の規則 | TBox（位置から） | var1: —; var2: 概念; var3: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,std.v_sum) ∧ from(var1,var2) ∧ new(var1,var3) → r_kpart(var2,var3)` |
| kpart_by_sum_fact_to | std | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念; var3: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,std.v_sum) ∧ to(var1,var2) ∧ new(var1,var3) → r_kpart(var2,var3)` |
| kdep_by_sum_fact_from | std | 定義の規則 | TBox（位置から） | var1: —; var2: 概念; var3: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,std.v_sum) ∧ from(var1,var2) ∧ new(var1,var3) → r_kdep(var3,var2)` |
| kdep_by_sum_fact_to | std | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 動詞・概念; var3: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,std.v_sum) ∧ to(var1,var2) ∧ new(var1,var3) → r_kdep(var3,var2)` |
| kpart_by_compose_fact | std | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,ontology.v_compose) ∧ from(var1,var2) ∧ to(var1,var3) → r_kpart(var2,var3)` |
| kdep_by_depend_fact | std | 定義の規則 | TBox・RBox（位置から） | var1: —; var2: 概念; var3: 動詞・概念 | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `of(var1,ontology.v_depend) ∧ from(var1,var2) ∧ to(var1,var3) → r_kdep(var2,var3)` |
| kdep_inherit | std | 定義の規則 | TBox | var1: 概念; var2: 概念; var3: 概念 | 再帰による伝播（道: r_ancestor） → 普遍代数（関係について閉じた集合） | 9 | `r_ancestor(var1,var3) ∧ r_kdep(var3,var2) → r_kdep(var1,var2)` |
| kdep_transitive | std | 定義の規則 | TBox（位置から） | var1: 概念; var2: 概念; var3: 概念 | 推移 → 順序の理論 | 0 | `r_kdep(var1,var3) ∧ r_kdep(var3,var2) → r_kdep(var1,var2)` |
| kdep_antisymmetric | std | 整合性制約 | TBox（位置から） | var1: 概念; var2: 概念 | 反対称 → 順序の理論 | 0 | `r_kdep(var1,var2) ∧ r_kdep(var2,var1) → same(var1,var2)` |
| kpart_transitive | std | 定義の規則 | TBox | var1: 概念; var2: 概念; var3: 概念 | 推移 → 順序の理論 | 516 | `r_kpart(var1,var3) ∧ r_kpart(var3,var2) → r_kpart(var1,var2)` |
| kpart_inherit | std | 定義の規則 | TBox | var1: 概念; var2: 概念; var3: 概念 | 再帰による伝播（道: r_ancestor） → 普遍代数（関係について閉じた集合） | 425 | `r_ancestor(var1,var3) ∧ r_kpart(var3,var2) → r_kpart(var1,var2)` |
| kpart_antisymmetric | std | 整合性制約 | TBox（位置から） | var1: 概念; var2: 概念 | 反対称 → 順序の理論 | 0 | `r_kpart(var1,var2) ∧ r_kpart(var2,var1) → same(var1,var2)` |
| closed_under | std | 整合性制約 | TBox・RBox（位置から） | var1: —; var2: —; var3: —; var4: —; var5: 動詞・概念 | その他の制約 → 未分類（要確認） | 0 | `r_op_of(var1,var2) ∧ from(var1,var4) ∧ r_in(var4,var3) ∧ r_closed_op(var3,var2) ∧ to(var1,var5) → r_in(var5,var3)` |
| closed_under_back | std | 整合性制約 | TBox（位置から） | var1: —; var2: —; var3: —; var4: —; var5: 概念 | その他の制約 → 未分類（要確認） | 0 | `r_op_of(var1,var2) ∧ to(var1,var4) ∧ r_in(var4,var3) ∧ r_closed_op(var3,var2) ∧ from(var1,var5) → r_in(var5,var3)` |
| closed_under_new | std | 整合性制約 | 当たる束縛なし | var1: —; var2: —; var3: —; var4: —; var5: — | その他の制約 → 未分類（要確認） | 0 | `r_op_of(var1,var2) ∧ from(var1,var4) ∧ r_in(var4,var3) ∧ r_closed_op(var3,var2) ∧ new(var1,var5) → r_in(var5,var3)` |
| closed_under_some | std | 整合性制約 | TBox・RBox（位置から） | var1: —; var2: —; var3: 概念; var4: 動詞・概念 | その他の制約 → 未分類（要確認） | 0 | `r_op_of(var1,var2) ∧ r_closed_verb(var2) ∧ from(var1,var3) ∧ to(var1,var4) → r_in_op(var3,var2) ∧ r_in_op(var4,var2)` |
| closed_under_mod | std | 整合性制約 | TBox・RBox・式（位置から） | var1: —; var2: 限定の式; var3: —; var4: 動詞・概念; var5: — | その他の制約 → 未分類（要確認） | 0 | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,true) ∧ r_in(var1,var5) ∧ r_closed_op(var5,var3) → r_in(var4,var5)` |
| closed_under_mod_back | std | 整合性制約 | TBox・式（位置から） | var1: 概念; var2: 限定の式; var3: —; var4: —; var5: — | その他の制約 → 未分類（要確認） | 0 | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,true) ∧ r_in(var4,var5) ∧ r_closed_op(var5,var3) → r_in(var1,var5)` |
| closed_under_mod_some | std | 整合性制約 | TBox・RBox・式（位置から） | var1: 概念; var2: 限定の式; var3: —; var4: 動詞・概念 | その他の制約 → 未分類（要確認） | 0 | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,true) ∧ r_closed_verb(var3) → r_in_op(var1,var3) ∧ r_in_op(var4,var3)` |
| closed_has_op | std | 整合性制約 | ABox・式・モジュール（位置から） | var1: 位置・個体・法則・領域 | その他の制約 → 未分類（要確認） | 0 | `r_ind_kind(var1,std.closed_set) → r_closed(var1)` |
| closed_op_ternary | std | 整合性制約 | 当たる束縛なし | var1: — | その他の制約 → 未分類（要確認） | 0 | `r_closed_verb(var1) → r_ternary(var1)` |
| op_defined | std | 整合性制約 | 当たる束縛なし | var1: —; var2: —; var3: — | その他の制約 → 未分類（要確認） | 0 | `r_in(var1,var2) ∧ r_closed_op(var2,var3) ∧ ¬r_collected(var1) → r_defined(var1,var3)` |
| closed_op_by_mod | std | 定義の規則 | ABox・TBox・RBox・式・モジュール（位置から） | var1: 位置・個体・法則・領域; var2: 概念; var3: 限定の式; var4: 動詞・概念 | 否定の前提 → 閉世界仮定（層に分けた否定） | 0 | `r_ind_kind(var1,var2) ∧ mod(var2,var3) ∧ of(var3,std.v_close) ∧ position(var3,from) ∧ with(var3,var4) ∧ ¬neg(var3,true) → r_closed_op(var1,var4)` |
| closed_by_op | std | 定義の規則 | 当たる束縛なし | var1: —; var2: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `r_closed_op(var1,var2) → r_closed(var1)` |
| closed_verb | std | 定義の規則 | 当たる束縛なし | var1: —; var2: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `r_closed_op(var1,var2) → r_closed_verb(var2)` |
| in_op | std | 定義の規則 | 当たる束縛なし | var1: —; var2: —; var3: — | 結合による定義 → 関係代数（依拠する理論なし） | 0 | `r_in(var1,var2) ∧ r_closed_op(var2,var3) → r_in_op(var1,var3)` |
| unique_names | runtime | 検査器が与える意味 | 実行 | — | （式なし） → 一意名仮説（UNA） | — | `（式なし）名前の違う個体は同じでない` |
| step | runtime | 検査器が与える意味 | 実行 | — | （式なし） → 操作的意味論 | — | `（式なし）前の状態が成り立つとき後の状態に置き換える` |
| frame | runtime | 検査器が与える意味 | 実行 | — | （式なし） → フレーム公理 | — | `（式なし）動詞が触れなかった文は変わらない` |
| halt | runtime | 検査器が与える意味 | 実行 | — | （式なし） → 操作的意味論 | — | `（式なし）当てはまる動詞がなければ止まる` |
| no_confusion | runtime | 検査器が与える意味 | 実行 | — | （式なし） → 一意名仮説（UNA）の一種（仮） | — | `（式なし）位置をずらした動詞を元の動詞の名前で書かない` |
