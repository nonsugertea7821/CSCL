# 実験F 結果（一度目の分類。自動生成。基準は README）

法則 218 件（law_rule 213、law_given 5）。いまはすべて公理（他から導いていない）。

## 軸2: 規則としての役割
- 定義の規則: 159
- 整合性制約: 54
- 検査器が与える意味: 5

## 軸1: 何について述べるか（区分の組ごと）
- 式・概念: 61
- 基礎の関係・存在・式・概念: 23
- 基礎の関係・存在・式・概念・軸: 21
- 個体の事実・基礎の関係・存在・式・概念: 18
- 式: 16
- 個体の事実・式・概念: 15
- 基礎の関係（両方の世界）: 10
- 概念: 9
- 不明・式・概念: 5
- モジュール・式: 5
- 実行: 5
- 基礎の関係・存在・式: 4
- 個体の事実・基礎の関係・存在・式・概念・軸: 4
- モジュール・基礎の関係・存在・式・概念・軸: 3
- 式・概念・軸: 3
- 基礎の関係・式・概念: 3
- モジュール: 3
- 基礎の関係・存在・軸: 2
- 個体の事実・基礎の関係・存在: 2
- 不明・個体の事実・式・概念: 1
- 基礎の関係・字句・存在: 1
- 基礎の関係・存在・概念: 1
- モジュール・基礎の関係・字句・存在: 1
- 個体の事実・式: 1
- モジュール・基礎の関係・存在: 1

## 軸3: 依拠する理論
- 未分類: 146
- 普遍代数: 16
- 部分全体論: 12
- 順序の理論: 11
- 存在論的依存の理論: 10
- 一意性: 7
- モジュール: 4
- 真理述語・可能世界: 3
- 自由論理: 2
- 部分型と変性: 2
- 一意名仮説: 2
- 操作的意味論: 2
- フレーム公理: 1

## 導かれる関係の区分（軸1の広げた結果）
- above: 基礎の関係・式・概念
- after: 基礎の関係
- exists: 基礎の関係・存在
- part: 基礎の関係
- r_acc: 基礎の関係・存在・式・概念・軸
- r_adds: 基礎の関係・存在・式・概念・軸
- r_ancestor: 式・概念
- r_below: 個体の事実・基礎の関係・存在・式・概念
- r_candidate: モジュール・基礎の関係・存在・式・概念・軸
- r_closed: 個体の事実・式・概念
- r_closed_op: 個体の事実・式・概念
- r_closed_verb: 個体の事実・式・概念
- r_collected: 式・概念
- r_concept: 式・概念
- r_deep_end: 個体の事実・基礎の関係・存在・式・概念・軸
- r_def_back: 基礎の関係・存在・式・概念
- r_def_edge: 基礎の関係・存在・式・概念
- r_def_neg: 基礎の関係・存在・式
- r_defined: 式・概念
- r_differ: 基礎の関係・存在・式・概念・軸
- r_end_from: 概念
- r_end_new_kind: 概念
- r_end_to: 概念
- r_entail: 式・概念・軸
- r_has: 基礎の関係・存在・式・概念・軸
- r_in: 式・概念
- r_in_op: 個体の事実・式・概念
- r_ind_kind: 個体の事実・式・概念
- r_isverb: 概念
- r_kdep: 式・概念
- r_kind: 個体の事実・基礎の関係・存在
- r_kind_up: 式・概念
- r_kmp: 個体の事実・基礎の関係・存在・式・概念
- r_kmw: 個体の事実・基礎の関係・存在・式・概念
- r_kpart: 式・概念
- r_lacks: 基礎の関係・存在・式・概念・軸
- r_limit: 式
- r_missing: モジュール・基礎の関係・存在・式・概念・軸
- r_mod_differ: 式・概念
- r_mod_lacks: 式・概念
- r_mod_part: 式・概念
- r_mod_part_up: 式・概念
- r_mod_whole: 式・概念
- r_mod_whole_up: 式・概念
- r_named: モジュール・式
- r_named_content: 式
- r_near: 基礎の関係・存在・式・概念・軸
- r_op_of: 式・概念
- r_overlap: 個体の事実・基礎の関係・存在・式・概念
- r_own: 基礎の関係・存在・式・概念・軸
- r_pair: 基礎の関係・存在・式・概念・軸
- r_parent: 式・概念
- r_part_fact: 個体の事実・式
- r_placed: 基礎の関係・存在・式・概念
- r_qualified: 式
- r_root: 基礎の関係・存在・式・概念
- r_same_slot: 式
- r_shallow: 個体の事実・基礎の関係・存在・式・概念・軸
- r_t_part: 式・概念
- r_t_role: 式・概念
- r_t_whole: 式・概念
- r_ternary: 概念
- r_two_ends: 概念
- r_verb: 式・概念
- r_visible: モジュール
- r_vpart_fn: 式
- r_vpart_ft: 式
- r_vpart_nf: 式
- r_vpart_nt: 式
- r_vpart_tf: 式
- r_vpart_tn: 式
- same: 基礎の関係・存在

## 全件
| 法則 | 領域 | 軸2 | 軸1 | 軸3 | 式 |
|---|---|---|---|---|---|
| exists_self_same | ontology | 定義の規則 | 基礎の関係（両方の世界） | 自由論理（式の形） | `exists(var1) → same(var1,var1)` |
| self_same_exists | ontology | 定義の規則 | 基礎の関係（両方の世界） | 自由論理（式の形） | `same(var1,var1) → exists(var1)` |
| part_transitive | ontology | 定義の規則 | 基礎の関係（両方の世界） | 部分全体論（式の形） | `part(var1,var3) ∧ part(var3,var2) → part(var1,var2)` |
| after_transitive | ontology | 定義の規則 | 基礎の関係（両方の世界） | 順序の理論（式の形） | `after(var1,var3) ∧ after(var3,var2) → after(var1,var2)` |
| part_antisymmetric | ontology | 整合性制約 | 基礎の関係（両方の世界） | 部分全体論（式の形） | `part(var1,var2) ∧ part(var2,var1) → same(var1,var2)` |
| after_asymmetric | ontology | 整合性制約 | 基礎の関係（両方の世界） | 順序の理論（式の形） | `after(var1,var2) → ¬after(var2,var1)` |
| depend_end_exists | ontology | 整合性制約 | 基礎の関係（両方の世界） | 存在論的依存の理論（式の形） | `exists(var1) ∧ depend(var1,var2) → exists(var2)` |
| involve_end_exists | ontology | 整合性制約 | 基礎の関係（両方の世界） | 存在論的依存の理論（式の形） | `exists(var1) ∧ involve(var1,var2) → exists(var2)` |
| kpart_by_mod_from | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,v_compose) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var1,var3)` |
| kpart_by_mod_to | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,v_compose) ∧ position(var2,to) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var3,var1)` |
| kpart_by_sum_part | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,v_sum) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var1,var3)` |
| kpart_by_sum_whole | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,v_sum) ∧ position(var2,new) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kpart(var3,var1)` |
| kdep_by_mod | std | 定義の規則 | 式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,v_depend) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kdep(var1,var3)` |
| kdep_by_sum | std | 定義の規則 | 式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,v_sum) ∧ position(var2,from) ∧ with(var2,var3) ∧ ¬neg(var2,var4) → r_kdep(var3,var1)` |
| kpart_by_sum_fact_from | std | 定義の規則 | 不明・式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `of(var1,v_sum) ∧ from(var1,var2) ∧ new(var1,var3) → r_kpart(var2,var3)` |
| kdep_by_sum_fact_from | std | 定義の規則 | 不明・式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `of(var1,v_sum) ∧ from(var1,var2) ∧ new(var1,var3) → r_kdep(var3,var2)` |
| kpart_by_sum_fact_to | std | 定義の規則 | 不明・式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `of(var1,v_sum) ∧ to(var1,var2) ∧ new(var1,var3) → r_kpart(var2,var3)` |
| kdep_by_sum_fact_to | std | 定義の規則 | 不明・式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `of(var1,v_sum) ∧ to(var1,var2) ∧ new(var1,var3) → r_kdep(var3,var2)` |
| kpart_by_compose_fact | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `of(var1,v_compose) ∧ from(var1,var2) ∧ to(var1,var3) → r_kpart(var2,var3)` |
| kdep_by_depend_fact | std | 定義の規則 | 式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `of(var1,v_depend) ∧ from(var1,var2) ∧ to(var1,var3) → r_kdep(var2,var3)` |
| kdep_inherit | std | 定義の規則 | 式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `r_ancestor(var1,var3) ∧ r_kdep(var3,var2) → r_kdep(var1,var2)` |
| kdep_transitive | std | 定義の規則 | 式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `r_kdep(var1,var3) ∧ r_kdep(var3,var2) → r_kdep(var1,var2)` |
| kdep_antisymmetric | std | 整合性制約 | 基礎の関係・存在・式・概念 | 存在論的依存の理論（種類の層）（名前による仮の分類） | `r_kdep(var1,var2) ∧ r_kdep(var2,var1) → same(var1,var2)` |
| closed_op_by_mod | std | 定義の規則 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_ind_kind(var1,var2) ∧ mod(var2,var3) ∧ of(var3,v_close) ∧ position(var3,from) ∧ with(var3,var4) ∧ ¬neg(var3,True) → r_closed_op(var1,var4)` |
| closed_by_op | std | 定義の規則 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_closed_op(var1,var2) → r_closed(var1)` |
| closed_verb | std | 定義の規則 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_closed_op(var1,var2) → r_closed_verb(var2)` |
| in_op | std | 定義の規則 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_in(var1,var2) ∧ r_closed_op(var2,var3) → r_in_op(var1,var3)` |
| closed_under | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_op_of(var1,var2) ∧ from(var1,var4) ∧ r_in(var4,var3) ∧ r_closed_op(var3,var2) ∧ to(var1,var5) → r_in(var5,var3)` |
| closed_under_back | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_op_of(var1,var2) ∧ to(var1,var4) ∧ r_in(var4,var3) ∧ r_closed_op(var3,var2) ∧ from(var1,var5) → r_in(var5,var3)` |
| closed_under_new | std | 整合性制約 | 不明・個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_op_of(var1,var2) ∧ from(var1,var4) ∧ r_in(var4,var3) ∧ r_closed_op(var3,var2) ∧ new(var1,var5) → r_in(var5,var3)` |
| closed_under_some | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_op_of(var1,var2) ∧ r_closed_verb(var2) ∧ from(var1,var3) ∧ to(var1,var4) → r_in_op(var3,var2) ∧ r_in_op(var4,var2)` |
| closed_under_mod | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,True) ∧ r_in(var1,var5) ∧ r_closed_op(var5,var3) → r_in(var4,var5)` |
| closed_under_mod_back | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,True) ∧ r_in(var4,var5) ∧ r_closed_op(var5,var3) → r_in(var1,var5)` |
| closed_under_mod_some | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,True) ∧ r_closed_verb(var3) → r_in_op(var1,var3) ∧ r_in_op(var4,var3)` |
| closed_has_op | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_ind_kind(var1,closed_set) → r_closed(var1)` |
| closed_op_ternary | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_closed_verb(var1) → r_ternary(var1)` |
| op_defined | std | 整合性制約 | 個体の事実・式・概念 | 普遍代数（名前による仮の分類） | `r_in(var1,var2) ∧ r_closed_op(var2,var3) ∧ ¬r_collected(var1) → r_defined(var1,var3)` |
| kpart_transitive | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `r_kpart(var1,var3) ∧ r_kpart(var3,var2) → r_kpart(var1,var2)` |
| kpart_inherit | std | 定義の規則 | 式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `r_ancestor(var1,var3) ∧ r_kpart(var3,var2) → r_kpart(var1,var2)` |
| kpart_antisymmetric | std | 整合性制約 | 基礎の関係・存在・式・概念 | 部分全体論（種類の層）（名前による仮の分類） | `r_kpart(var1,var2) ∧ r_kpart(var2,var1) → same(var1,var2)` |
| parent_by_extends | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `extends(var1,var2) → r_parent(var1,var2)` |
| parent_by_is | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `mod(var1,var3) ∧ of(var3,is) ∧ position(var3,from) ∧ with(var3,var2) ∧ ¬neg(var3,True) → r_parent(var1,var2)` |
| ancestor_by_parent | syntax | 定義の規則 | 式・概念 | 順序の理論（名前による仮の分類） | `r_parent(var1,var2) → r_ancestor(var1,var2)` |
| ancestor_by_step | syntax | 定義の規則 | 式・概念 | 順序の理論（名前による仮の分類） | `r_parent(var1,var3) ∧ r_ancestor(var3,var2) → r_ancestor(var1,var2)` |
| acyclic | syntax | 整合性制約 | 基礎の関係・存在・式・概念 | 順序の理論（名前による仮の分類） | `r_ancestor(var1,var2) → ¬same(var1,var2)` |
| inherit_from_own | syntax | 定義の規則 | 概念 | 未分類（要確認） | `from(var1,var2) → r_end_from(var1,var2)` |
| inherit_from | syntax | 定義の規則 | 概念 | 未分類（要確認） | `extends(var1,var3) ∧ r_end_from(var3,var2) ∧ ¬from(var1,var4) → r_end_from(var1,var2)` |
| inherit_to_own | syntax | 定義の規則 | 概念 | 未分類（要確認） | `to(var1,var2) → r_end_to(var1,var2)` |
| inherit_to | syntax | 定義の規則 | 概念 | 未分類（要確認） | `extends(var1,var3) ∧ r_end_to(var3,var2) ∧ ¬to(var1,var4) → r_end_to(var1,var2)` |
| inherit_new_kind_own | syntax | 定義の規則 | 概念 | 未分類（要確認） | `new_kind(var1,var2) → r_end_new_kind(var1,var2)` |
| inherit_new_kind | syntax | 定義の規則 | 概念 | 未分類（要確認） | `extends(var1,var3) ∧ r_end_new_kind(var3,var2) ∧ ¬new_kind(var1,var4) → r_end_new_kind(var1,var2)` |
| kind_up_by_parent | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_parent(var1,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_from | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `form(var1,var3) ∧ position(var1,from) ∧ r_end_from(var3,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_to | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `form(var1,var3) ∧ position(var1,to) ∧ r_end_to(var3,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_new | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `form(var1,var3) ∧ position(var1,new) ∧ r_end_new_kind(var3,var2) → r_kind_up(var1,var2)` |
| kind_up_by_form_new_any | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `form(var1,var3) ∧ position(var1,new) ∧ ¬r_end_new_kind(var3,var4) → r_kind_up(var1,any)` |
| below_self | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `exists(var1) → r_below(var1,var1)` |
| below_any | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `exists(var1) → r_below(var1,any)` |
| mod_new_no_with | syntax | 整合性制約 | 式 | 未分類（要確認） | `mod(var1,var2) ∧ position(var2,new) ∧ with(var2,var3) → ¬with(var2,var3)` |
| is_from_with_concept | syntax | 整合性制約 | 式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,is) ∧ position(var2,from) ∧ with(var2,var3) → r_concept(var3)` |
| two_ends_by_ends | syntax | 定義の規則 | 概念 | 未分類（要確認） | `r_end_from(var1,var2) ∧ r_end_to(var1,var3) → r_two_ends(var1)` |
| verb_ref_with_verb_from | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ with(var2,var4) ∧ r_end_to(var3,var5) ∧ r_below(var5,ontology.verb_ref) → r_two_ends(var4)` |
| verb_ref_with_verb_to | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ with(var2,var4) ∧ r_end_from(var3,var5) ∧ r_below(var5,ontology.verb_ref) → r_two_ends(var4)` |
| overlap_down | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_below(var1,var2) → r_overlap(var1,var2)` |
| overlap_up | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_below(var2,var1) → r_overlap(var1,var2)` |
| below_by_is | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `is(var1,var3) ∧ r_below(var3,var2) → r_below(var1,var2)` |
| mod_fits_from | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ extends(var1,var4) ∧ r_end_from(var3,var5) → r_overlap(var4,var5)` |
| mod_fits_to | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ extends(var1,var4) ∧ r_end_to(var3,var5) → r_overlap(var4,var5)` |
| mod_with_fits_from | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ with(var2,var4) ∧ r_end_to(var3,var5) ∧ ¬r_below(var5,ontology.kind) → r_overlap(var4,var5)` |
| mod_with_fits_to | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ with(var2,var4) ∧ r_end_from(var3,var5) ∧ ¬r_below(var5,ontology.kind) → r_overlap(var4,var5)` |
| mod_with_named | syntax | 整合性制約 | モジュール・式 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) → r_named(var4,var4)` |
| named_by_domain | syntax | 定義の規則 | モジュール・式 | 未分類（要確認） | `domain(var1,var2) → r_named(var1,var1)` |
| named_any | syntax | 定義の規則 | モジュール・式 | 未分類（要確認） | `with(var1,any) → r_named(any,any)` |
| one_spelling | syntax | 整合性制約 | 基礎の関係・字句・存在 | 一意性（名前による仮の分類） | `r_written(var1,var2) ∧ r_written(var1,var3) → same(var2,var3)` |
| below_by_step | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_kind_up(var1,var3) ∧ r_below(var3,var2) → r_below(var1,var2)` |
| narrow_from | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 部分型と変性（名前による仮の分類） | `from(var1,var2) ∧ extends(var1,var3) ∧ r_end_from(var3,var4) ∧ r_end_to(var3,var5) → r_below(var2,var4)` |
| narrow_to | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 部分型と変性（名前による仮の分類） | `to(var1,var2) ∧ extends(var1,var3) ∧ r_end_to(var3,var4) ∧ r_end_from(var3,var5) → r_below(var2,var4)` |
| limit_by_mod | syntax | 定義の規則 | 式 | 未分類（要確認） | `mod(var1,var2) → r_limit(var1,var2)` |
| limit_by_val | syntax | 定義の規則 | 式 | 未分類（要確認） | `val(var1,var2) → r_limit(var1,var2)` |
| limit_by_cmp | syntax | 定義の規則 | 式 | 未分類（要確認） | `cmp(var1,var2) → r_limit(var1,var2)` |
| single | syntax | 整合性制約 | 基礎の関係・存在・式 | 未分類（要確認） | `r_limit(var1,var2) ∧ r_limit(var1,var3) → same(var2,var3)` |
| own_by_limit | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_limit(var1,var2) → r_own(var1,var2)` |
| own_by_from | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `from(var1,var2) → r_own(var1,var2)` |
| own_by_to | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `to(var1,var2) → r_own(var1,var2)` |
| own_by_new_kind | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `new_kind(var1,var2) → r_own(var1,var2)` |
| own_by_axis | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `axis(var1,var2) ∧ exists(var1) → r_own(var1,var2)` |
| acc_own | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_own(var1,var2) → r_acc(var1,var2)` |
| acc_ancestor | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 順序の理論（名前による仮の分類） | `r_ancestor(var1,var3) ∧ r_own(var3,var2) → r_acc(var1,var2)` |
| adds | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_parent(var1,var3) ∧ r_own(var1,var2) ∧ ¬r_has(var3,var2) → r_adds(var1,var3)` |
| concept_kind | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `extends(var1,var2) ∧ ¬of(var1,var3) ∧ ¬form(var1,var3) ∧ ¬holds(var1,var3) ∧ ¬pre(var1,var3) ∧ ¬r_verb(var1) → r_concept(var1)` |
| root_kind | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `exists(var1) ∧ ¬extends(var1,var2) ∧ ¬form(var1,var2) ∧ ¬of(var1,var2) ∧ ¬holds(var1,var2) ∧ ¬pre(var1,var2) ∧ ¬same(var1,any) → r_root(var1)` |
| verb_by_holds | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `holds(var1,var2) → r_verb(var1)` |
| verb_by_pre | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `pre(var1,var2) → r_verb(var1)` |
| verb_inherit | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_parent(var1,var2) ∧ r_verb(var2) → r_verb(var1)` |
| placed_root | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `r_root(var1) → r_placed(var1)` |
| placed_by_mod_from | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ ¬neg(var2,True) ∧ r_end_from(var3,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_to | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ ¬neg(var2,True) ∧ r_end_to(var3,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_new | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,new) ∧ ¬neg(var2,True) ∧ r_end_new_kind(var3,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_up_from | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,from) ∧ ¬neg(var2,True) ∧ r_ancestor(var3,var5) ∧ r_end_from(var5,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_up_to | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,to) ∧ ¬neg(var2,True) ∧ r_ancestor(var3,var5) ∧ r_end_to(var5,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_mod_up_new | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ position(var2,new) ∧ ¬neg(var2,True) ∧ r_ancestor(var3,var5) ∧ r_end_new_kind(var5,var4) ∧ r_placed(var4) → r_placed(var1)` |
| placed_by_form | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `form(var1,var2) ∧ r_kind_up(var1,var3) ∧ ¬r_parent(var1,var3) ∧ r_placed(var3) → r_placed(var1)` |
| placed_by_parent | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `r_parent(var1,var2) ∧ r_placed(var2) ∧ ¬r_root(var2) → r_placed(var1)` |
| placed_deduced | syntax | 整合性制約 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `r_concept(var1) ∧ ¬r_verb(var1) → r_placed(var1)` |
| monotone | syntax | 整合性制約 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_parent(var1,var2) ∧ r_concept(var1) ∧ r_concept(var2) → r_adds(var1,var2)` |
| parents_unordered | syntax | 整合性制約 | 式・概念 | 未分類（要確認） | `r_parent(var1,var2) ∧ r_parent(var1,var3) → ¬r_ancestor(var2,var3)` |
| sibling | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_parent(var1,var3) ∧ r_parent(var2,var3) ∧ r_concept(var1) ∧ r_concept(var2) ∧ ¬same(var1,var2) → r_pair(var1,var2)` |
| pair_near | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_near(var1,var2) → r_pair(var1,var2)` |
| pair_back | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_near(var2,var1) → r_pair(var1,var2)` |
| mod_lacks_with | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ with(var2,var3) ∧ ¬with(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_neg | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ neg(var2,var3) ∧ ¬neg(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_quant | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ quant(var2,var3) ∧ ¬quant(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_at | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ at(var2,var3) ∧ ¬at(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_extends | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ extends(var2,var3) ∧ ¬extends(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_lacks_mod | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ mod(var2,var3) ∧ ¬mod(var1,var3) → r_mod_lacks(var1,var2)` |
| mod_differ_left | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_mod_lacks(var1,var2) → r_mod_differ(var1,var2)` |
| mod_differ_right | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_mod_lacks(var2,var1) → r_mod_differ(var1,var2)` |
| one_mod | syntax | 整合性制約 | 基礎の関係・存在・式・概念 | 一意性（名前による仮の分類） | `r_same_slot(var1,var2) ∧ exists(var1) ∧ exists(var2) ∧ ¬same(var1,var2) → r_mod_differ(var1,var2)` |
| one_form | syntax | 整合性制約 | 基礎の関係・存在・式・概念 | 一意性（名前による仮の分類） | `form(var1,var3) ∧ form(var2,var3) ∧ position(var1,var4) ∧ position(var2,var4) → same(var1,var2)` |
| lacks | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_pair(var1,var2) ∧ r_acc(var2,var3) ∧ ¬r_has(var1,var3) → r_lacks(var1,var2)` |
| differ_left | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_lacks(var1,var2) → r_differ(var1,var2)` |
| differ_right | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_lacks(var2,var1) → r_differ(var1,var2)` |
| one_name | syntax | 整合性制約 | 基礎の関係・存在・式・概念・軸 | 一意性（名前による仮の分類） | `r_pair(var1,var2) → r_differ(var1,var2)` |
| one_structure | syntax | 整合性制約 | 基礎の関係・存在・概念 | 一意性（名前による仮の分類） | `sig_class(var1,var3) ∧ sig_class(var2,var3) → same(var1,var2)` |
| specific_candidate | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_parent(var1,var3) ∧ r_ancestor(var2,var3) ∧ r_concept(var1) ∧ r_concept(var2) ∧ r_own(var2,var4) ∧ ¬same(var1,var2) ∧ ¬r_ancestor(var1,var2) ∧ ¬r_ancestor(var2,var1) → r_near(var1,var2)` |
| sees | syntax | 定義の規則 | モジュール・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_near(var1,var2) ∧ domain(var1,var3) ∧ domain(var2,var4) ∧ r_visible(var3,var4) → r_candidate(var1,var2)` |
| qualified_by_neg | syntax | 定義の規則 | 式 | 未分類（要確認） | `neg(var1,var2) → r_qualified(var1)` |
| qualified_by_quant | syntax | 定義の規則 | 式 | 未分類（要確認） | `quant(var1,var2) → r_qualified(var1)` |
| qualified_by_at | syntax | 定義の規則 | 式 | 未分類（要確認） | `at(var1,var2) → r_qualified(var1)` |
| same_slot | syntax | 定義の規則 | 式 | 未分類（要確認） | `of(var1,var3) ∧ of(var2,var3) ∧ position(var1,var4) ∧ position(var2,var4) → r_same_slot(var1,var2)` |
| entail_by_with | syntax | 定義の規則 | 式・概念・軸 | 未分類（要確認） | `r_same_slot(var1,var2) ∧ with(var1,var3) ∧ with(var2,var4) ∧ r_ancestor(var3,var4) ∧ ¬r_qualified(var1) ∧ ¬r_qualified(var2) → r_entail(var1,var2)` |
| entail_by_axis | syntax | 定義の規則 | 式・概念・軸 | 未分類（要確認） | `axis(var3,var1) ∧ axis(var1,var2) → r_entail(var1,var2)` |
| entail_by_axis_step | syntax | 定義の規則 | 式・概念・軸 | 未分類（要確認） | `r_entail(var1,var2) ∧ axis(var2,var3) → r_entail(var1,var3)` |
| deep_end | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_own(var1,var2) ∧ with(var2,var3) ∧ exists(var3) ∧ r_ancestor(var3,var4)[at={'count': {'gt': 2}}] → r_deep_end(var1)` |
| shallow_ends | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_own(var1,var2) ∧ with(var2,var3) ∧ exists(var3) ∧ ¬r_deep_end(var1) → r_shallow(var1)` |
| deep_end_ind | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_own(var1,var2) ∧ with(var2,var3) ∧ r_ind_kind(var3,var4)[at={'count': {'gt': 2}}] → r_deep_end(var1)` |
| shallow_ends_ind | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_own(var1,var2) ∧ with(var2,var3) ∧ r_ind_kind(var3,var4) ∧ ¬r_deep_end(var1) → r_shallow(var1)` |
| above_by_ancestor | syntax | 定義の規則 | 基礎の関係・式・概念 | 順序の理論（名前による仮の分類） | `r_ancestor(var1,var2) → above(var1,var2)` |
| above_by_fact | syntax | 定義の規則 | 基礎の関係・式・概念 | 順序の理論（名前による仮の分類） | `of(var1,v_above) ∧ from(var1,var2) ∧ to(var1,var3) → above(var2,var3)` |
| above_is_ancestor | syntax | 整合性制約 | 基礎の関係・式・概念 | 順序の理論（名前による仮の分類） | `above(var1,var2) → r_ancestor(var1,var2)` |
| above_asymmetric | syntax | 整合性制約 | 基礎の関係（両方の世界） | 順序の理論（式の形） | `above(var1,var2) → ¬above(var2,var1)` |
| above_transitive | syntax | 整合性制約 | 基礎の関係（両方の世界） | 順序の理論（式の形） | `above(var1,var2) ∧ above(var2,var3) → above(var1,var3)` |
| has_by_depth | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `of(var2,v_above) ∧ position(var2,from) ∧ at(var2,count:
  gt: 2) ∧ exists(var1) ∧ above(var1,var3)[at={'count': {'gt': 2}}] → r_has(var1,var2)` |
| at_axis | syntax | 整合性制約 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `with(var1,var2) ∧ axis(var1,var3) ∧ r_entail(var3,var4) ∧ r_has(var2,var4) → r_has(var2,var3)` |
| has_by_acc | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_acc(var1,var2) → r_has(var1,var2)` |
| has_by_entail | syntax | 定義の規則 | 基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_acc(var1,var3) ∧ r_entail(var3,var2) → r_has(var1,var2)` |
| specific_missing | syntax | 定義の規則 | モジュール・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_candidate(var1,var2) ∧ r_acc(var2,var3) ∧ ¬r_acc(var1,var3) → r_missing(var1,var2)` |
| specific | syntax | 整合性制約 | モジュール・基礎の関係・存在・式・概念・軸 | 未分類（要確認） | `r_candidate(var1,var2) → r_missing(var1,var2)` |
| unique_in_domain | syntax | 整合性制約 | モジュール・基礎の関係・字句・存在 | 一意性（名前による仮の分類） | `display(var1,var3) ∧ display(var2,var3) ∧ domain(var1,var4) ∧ domain(var2,var4) → same(var1,var2)` |
| visible_self | syntax | 定義の規則 | モジュール | モジュール（名前による仮の分類） | `domain(var1,var3) → r_visible(var3,var3)` |
| visible_use | syntax | 定義の規則 | モジュール | モジュール（名前による仮の分類） | `v_use(var1,var2) → r_visible(var1,var2)` |
| visible_trans | syntax | 定義の規則 | モジュール | モジュール（名前による仮の分類） | `r_visible(var1,var2) ∧ r_visible(var2,var3) → r_visible(var1,var3)` |
| layered | syntax | 整合性制約 | モジュール・式 | モジュール（名前による仮の分類） | `refer(var1,var2) ∧ domain(var1,var3) ∧ domain(var2,var4) → r_visible(var3,var4)` |
| truth_two | syntax | 整合性制約 | 基礎の関係・存在・軸 | 真理述語・可能世界（名前による仮の分類） | `exists(truth) → value(truth,True) ∧ value(truth,False)` |
| truth_only | syntax | 整合性制約 | 基礎の関係・存在・軸 | 真理述語・可能世界（名前による仮の分類） | `value(truth,var1) ∧ ¬same(var1,True) → same(var1,False)` |
| named_content | syntax | 定義の規則 | 式 | 未分類（要確認） | `mod_content(var1,var2) → r_named_content(var2)` |
| named_mod_use | syntax | 整合性制約 | 式 | 未分類（要確認） | `mod(var1,var2) ∧ mod_content(var3,var2) → mod_by_name(var1,var2)` |
| named_mod_share | syntax | 整合性制約 | 基礎の関係・存在・式 | 未分類（要確認） | `mod(var1,var2) ∧ mod(var3,var2) ∧ ¬same(var1,var3) → r_named_content(var2)` |
| vpart_ft | syntax | 定義の規則 | 式 | 未分類（要確認） | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,from) ∧ part_to(var1,var4) ∧ position(var4,to) → r_vpart_ft(var2)` |
| vpart_tf | syntax | 定義の規則 | 式 | 未分類（要確認） | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,to) ∧ part_to(var1,var4) ∧ position(var4,from) → r_vpart_tf(var2)` |
| vpart_fn | syntax | 定義の規則 | 式 | 未分類（要確認） | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,from) ∧ part_to(var1,var4) ∧ position(var4,new) → r_vpart_fn(var2)` |
| vpart_tn | syntax | 定義の規則 | 式 | 未分類（要確認） | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,to) ∧ part_to(var1,var4) ∧ position(var4,new) → r_vpart_tn(var2)` |
| vpart_nf | syntax | 定義の規則 | 式 | 未分類（要確認） | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,new) ∧ part_to(var1,var4) ∧ position(var4,from) → r_vpart_nf(var2)` |
| vpart_nt | syntax | 定義の規則 | 式 | 未分類（要確認） | `part_of_verb(var1,var2) ∧ part_from(var1,var3) ∧ position(var3,new) ∧ part_to(var1,var4) ∧ position(var4,to) → r_vpart_nt(var2)` |
| role_part_from | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,from) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_ft(var2) → r_t_part(var1)` |
| role_part_to | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,to) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_tf(var2) → r_t_part(var1)` |
| role_part_from_new | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,from) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_fn(var2) → r_t_part(var1)` |
| role_part_to_new | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,to) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_tn(var2) → r_t_part(var1)` |
| role_whole_from | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,from) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_tf(var2) → r_t_whole(var1)` |
| role_whole_to | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,to) ∧ ¬r_end_new_kind(var2,var3) ∧ r_vpart_ft(var2) → r_t_whole(var1)` |
| role_whole_from_new | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,from) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_nf(var2) → r_t_whole(var1)` |
| role_whole_to_new | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,var2) ∧ position(var1,to) ∧ r_end_new_kind(var2,var3) ∧ r_vpart_nt(var2) → r_t_whole(var1)` |
| mod_part | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ with(var2,var3) ∧ ¬neg(var2,True) ∧ r_t_part(var2) → r_mod_part(var1,var3)` |
| mod_part_up_own | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_mod_part(var1,var2) → r_mod_part_up(var1,var2)` |
| mod_part_up_step | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_parent(var1,var3) ∧ r_mod_part_up(var3,var2) → r_mod_part_up(var1,var2)` |
| mod_whole | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ with(var2,var3) ∧ ¬neg(var2,True) ∧ r_t_whole(var2) → r_mod_whole(var1,var3)` |
| mod_whole_up_own | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_mod_whole(var1,var2) → r_mod_whole_up(var1,var2)` |
| mod_whole_up_step | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_parent(var1,var3) ∧ r_mod_whole_up(var3,var2) → r_mod_whole_up(var1,var2)` |
| kind_is | syntax | 定義の規則 | 個体の事実・基礎の関係・存在 | 未分類（要確認） | `is(var1,var2) → r_kind(var1,var2)` |
| kind_self | syntax | 定義の規則 | 個体の事実・基礎の関係・存在 | 未分類（要確認） | `exists(var1) → r_kind(var1,var1)` |
| part_fact | syntax | 定義の規則 | 個体の事実・式 | 未分類（要確認） | `fact_verb(var1,var2) ∧ r_vpart_ft(var2) ∧ fact_from(var1,var3) ∧ fact_to(var1,var4) → r_part_fact(var3,var4)` |
| kmp | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_kind(var1,var2) ∧ r_mod_part_up(var2,var3) → r_kmp(var1,var3)` |
| kmw | syntax | 定義の規則 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_kind(var1,var2) ∧ r_mod_whole_up(var2,var3) → r_kmw(var1,var3)` |
| part_dir_part | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_part_fact(var1,var2) ∧ r_kmp(var2,var3) ∧ r_kind(var1,var4) → ¬r_below(var4,var3)` |
| part_dir_whole | syntax | 整合性制約 | 個体の事実・基礎の関係・存在・式・概念 | 未分類（要確認） | `r_part_fact(var1,var2) ∧ r_kmw(var1,var3) ∧ r_kind(var2,var4) → ¬r_below(var4,var3)` |
| role_any_part | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_t_part(var1) → r_t_role(var1)` |
| role_any_whole | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_t_whole(var1) → r_t_role(var1)` |
| isverb | syntax | 定義の規則 | 概念 | 未分類（要確認） | `r_end_from(var1,var2) ∧ r_end_to(var1,var3) → r_isverb(var1)` |
| world_unique | syntax | 整合性制約 | モジュール・基礎の関係・存在 | 一意性（名前による仮の分類） | `presume(var1,var2) ∧ presume(var1,var3) → same(var2,var3)` |
| world_rule | syntax | 整合性制約 | モジュール・式 | 真理述語・可能世界（名前による仮の分類） | `assume_neg(var1,true) ∧ law_domain(var1,var2) → presume(var2,closed_world)` |
| def_by_extends | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `extends(var1,var2) ∧ exists(var2) → r_def_edge(var1,var2)` |
| def_by_with | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `with(var1,var2) ∧ exists(var1) ∧ exists(var2) → r_def_edge(var1,var2)` |
| def_by_mod | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `mod(var1,var3) ∧ with(var3,var2) ∧ exists(var2) → r_def_edge(var1,var2)` |
| def_neg_with | syntax | 定義の規則 | 基礎の関係・存在・式 | 未分類（要確認） | `with(var1,var2) ∧ neg(var1,true) ∧ exists(var1) ∧ exists(var2) → r_def_neg(var1,var2)` |
| def_neg_mod | syntax | 定義の規則 | 基礎の関係・存在・式 | 未分類（要確認） | `mod(var1,var3) ∧ with(var3,var2) ∧ neg(var3,true) ∧ exists(var2) → r_def_neg(var1,var2)` |
| def_back_start | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `r_def_neg(var1,var2) → r_def_back(var2,var1)` |
| def_back_step | syntax | 定義の規則 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `r_def_back(var1,var2) ∧ r_def_edge(var1,var3) → r_def_back(var3,var2)` |
| stratified_rule | syntax | 整合性制約 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `r_def_neg(var1,var2) → ¬r_def_back(var1,var1)` |
| in_by_collect | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,v_collect) ∧ from(var1,var2) ∧ to(var1,var3) → r_in(var3,var2)` |
| in_inherit | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_in(var1,var2) ∧ r_ancestor(var3,var1) → r_in(var3,var2)` |
| ind_kind_self | syntax | 定義の規則 | 個体の事実・式・概念 | 未分類（要確認） | `is(var1,var2) → r_ind_kind(var1,var2)` |
| ind_kind_step | syntax | 定義の規則 | 個体の事実・式・概念 | 未分類（要確認） | `is(var1,var3) ∧ r_ancestor(var3,var2) → r_ind_kind(var1,var2)` |
| ternary_verb | syntax | 定義の規則 | 概念 | 未分類（要確認） | `r_end_new_kind(var1,var2) → r_ternary(var1)` |
| op_of_self | syntax | 定義の規則 | 式・概念 | 普遍代数（名前による仮の分類） | `of(var1,var2) → r_op_of(var1,var2)` |
| op_of_up | syntax | 定義の規則 | 式・概念 | 普遍代数（名前による仮の分類） | `of(var1,var3) ∧ r_ancestor(var3,var2) → r_op_of(var1,var2)` |
| defined_by_fact_from | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_op_of(var1,var2) ∧ from(var1,var3) → r_defined(var3,var2)` |
| defined_by_fact_to | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_op_of(var1,var2) ∧ to(var1,var3) → r_defined(var3,var2)` |
| defined_by_fact_new | syntax | 定義の規則 | 不明・式・概念 | 未分類（要確認） | `r_op_of(var1,var2) ∧ new(var1,var3) → r_defined(var3,var2)` |
| defined_by_mod | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,True) → r_defined(var1,var3)` |
| defined_by_mod_with | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `mod(var1,var2) ∧ of(var2,var3) ∧ with(var2,var4) ∧ ¬neg(var2,True) → r_defined(var4,var3)` |
| defined_inherit | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `r_defined(var1,var2) ∧ r_ancestor(var3,var1) → r_defined(var3,var2)` |
| collection_level | syntax | 整合性制約 | 基礎の関係・存在・式・概念 | 未分類（要確認） | `of(var1,v_collect) ∧ to(var1,var2) → ¬r_ancestor(var2,kind_collection) ∧ ¬same(var2,kind_collection)` |
| collected_kind | syntax | 定義の規則 | 式・概念 | 未分類（要確認） | `of(var1,v_collect) ∧ to(var1,var2) → r_collected(var2)` |
| unique_names | runtime | 検査器が与える意味 | 実行 | 一意名仮説（UNA） | `（式なし）名前の違う個体は同じでない` |
| step | runtime | 検査器が与える意味 | 実行 | 操作的意味論 | `（式なし）前の状態が成り立つとき後の状態に置き換える` |
| frame | runtime | 検査器が与える意味 | 実行 | フレーム公理 | `（式なし）動詞が触れなかった文は変わらない` |
| halt | runtime | 検査器が与える意味 | 実行 | 操作的意味論 | `（式なし）当てはまる動詞がなければ止まる` |
| no_confusion | runtime | 検査器が与える意味 | 実行 | 一意名仮説（UNA）の一種（仮） | `（式なし）位置をずらした動詞を元の動詞の名前で書かない` |
