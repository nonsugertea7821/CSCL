# 実験G 結果（自動生成。基準は README）

種 4501 文、Python が閉じた世界 67424 文、Lean が閉じた世界 67424 文。Lean の実行時間: 閉じる 174 ms、G3 の検査 96 ms、G4（規則159件を1件ずつ抜いて閉じなおす）36076 ms。

## G1 規則の依存（v_derive 159件）
導く関係が基礎の関係か r_* か、再帰するか（導く関係が、前提の関係から辺をたどって自分に戻る）、前提に否定か個数の限定があるか。

| 導く先 | 再帰 | 前提 | 件数 |
|---|---|---|---|
| r_* を導く | 再帰 | 否定・個数あり | 20 |
| r_* を導く | 再帰 | 否定・個数なし | 40 |
| r_* を導く | 再帰なし | 否定・個数あり | 27 |
| r_* を導く | 再帰なし | 否定・個数なし | 66 |
| 基礎の関係を導く | 再帰 | 否定・個数なし | 4 |
| 基礎の関係を導く | 再帰なし | 否定・個数なし | 2 |

再帰する関係: 20 個（after, exists, part, r_ancestor, r_below, r_def_back, r_defined, r_end_from, r_end_new_kind, r_end_to, r_entail, r_in, r_kdep, r_kpart, r_mod_part_up, r_mod_whole_up, r_placed, r_verb, r_visible, same）

層ごとの規則の数: 層0: 99, 層1: 45, 層2: 15
導く関係の層が割れて型検査器が飛ばす規則: 0 件

## G2 閉じた世界の再現
Python にだけある文: 0（20件まで表示）、Lean にだけある文: 0（20件まで表示）。
関係ごとの食い違い（0 でない行だけ）:

| 関係 | Lean の文数 | Python の文数 | Lean にだけ | Python にだけ |
|---|---|---|---|---|
| （なし） | | | | |

比べた関係は 98 個、合計 67424 文。

## G3 求める文の検査（v_require 54件）
Lean が見つけた、破られた束縛: 0 件。

## G4 規則を1件抜く
規則 159 件を1件ずつ抜いて閉じなおした。閉じた世界の文が変わった規則: 112 件、変わらなかった規則: 47 件。
ここで「減る」は、全部の規則で閉じた世界にあって、抜いたあとの世界に無い文。「増える」は逆（否定の前提のために起こりうる）。

### 文が変わった規則
| 規則 | 減る文 | 増える文 | 減る関係（文数） |
|---|---|---|---|
| parent_by_extends | 42301 | 91 | above:812, r_acc:588, r_adds:200, r_ancestor:812, r_below:3197, r_candidate:2580, r_deep_end:82, r_defined:345, r_differ:5698, r_entail:61, r_has:904, r_ind_kind:1898, r_kdep:7, r_kind_up:233, r_kmp:138, r_kmw:267, r_kpart:297, r_lacks:5635, r_missing:2580, r_mod_part_up:52, r_mod_whole_up:42, r_near:3292, r_op_of:188, r_overlap:6394, r_pair:5698, r_parent:233, r_placed:59, r_verb:9 |
| ancestor_by_parent | 28821 | 84 | above:812, r_acc:588, r_ancestor:812, r_candidate:2580, r_deep_end:82, r_defined:345, r_differ:4812, r_entail:61, r_has:904, r_ind_kind:1898, r_kdep:7, r_kpart:297, r_lacks:4751, r_missing:2580, r_near:3292, r_op_of:188, r_pair:4812 |
| own_by_limit | 26626 | 0 | r_acc:723, r_adds:157, r_candidate:2580, r_deep_end:82, r_differ:5698, r_has:869, r_lacks:5635, r_missing:2580, r_near:3292, r_own:158, r_pair:4812, r_shallow:40 |
| limit_by_mod | 25898 | 0 | r_acc:717, r_adds:153, r_candidate:2494, r_deep_end:82, r_differ:5466, r_has:863, r_lacks:5519, r_limit:154, r_missing:2494, r_near:3176, r_own:154, r_pair:4586, r_shallow:40 |
| concept_kind | 25640 | 0 | r_candidate:2580, r_concept:157, r_differ:5698, r_lacks:5635, r_missing:2580, r_near:3292, r_pair:5698 |
| ancestor_by_step | 24341 | 83 | above:579, r_acc:386, r_ancestor:579, r_candidate:1829, r_deep_end:82, r_differ:4812, r_entail:29, r_has:636, r_ind_kind:1587, r_lacks:4751, r_missing:1829, r_near:2406, r_op_of:24, r_pair:4812 |
| specific_candidate | 22827 | 0 | r_candidate:2580, r_differ:4812, r_lacks:4751, r_missing:2580, r_near:3292, r_pair:4812 |
| same_slot | 13123 | 35 | r_entail:61, r_has:146, r_mod_differ:4290, r_mod_lacks:4172, r_same_slot:4454 |
| lacks | 11333 | 0 | r_differ:5698, r_lacks:5635 |
| below_self | 11168 | 0 | r_below:3816, r_overlap:7352 |
| kind_up_by_parent | 9824 | 0 | r_below:3197, r_kind_up:233, r_overlap:6394 |
| below_by_step | 9675 | 0 | r_below:3225, r_overlap:6450 |
| below_by_is | 8493 | 0 | r_below:2831, r_overlap:5662 |
| acc_own | 5354 | 1 | r_acc:221, r_differ:886, r_has:267, r_lacks:3229, r_missing:751 |
| sees | 5160 | 0 | r_candidate:2580, r_missing:2580 |
| pair_near | 4934 | 0 | r_differ:122, r_lacks:2406, r_pair:2406 |
| pair_back | 4751 | 0 | r_lacks:2345, r_pair:2406 |
| mod_lacks_with | 4510 | 0 | r_mod_differ:1792, r_mod_lacks:2718 |
| overlap_down | 4127 | 0 | r_overlap:4127 |
| overlap_up | 4127 | 0 | r_overlap:4127 |
| visible_self | 3732 | 0 | r_candidate:1863, r_missing:1863, r_visible:6 |
| specific_missing | 2580 | 0 | r_missing:2580 |
| ind_kind_step | 1898 | 0 | r_ind_kind:1898 |
| below_any | 1764 | 0 | r_below:588, r_overlap:1176 |
| inherit_from_own | 1762 | 0 | r_below:497, r_end_from:44, r_isverb:44, r_kind_up:16, r_overlap:994, r_placed:123, r_two_ends:44 |
| kind_up_by_form_from | 1521 | 0 | r_below:497, r_kind_up:16, r_overlap:994, r_placed:14 |
| visible_use | 1451 | 0 | r_candidate:717, r_missing:717, r_visible:17 |
| acc_ancestor | 1306 | 42 | r_acc:588, r_differ:18, r_has:674, r_lacks:19, r_missing:7 |
| above_by_ancestor | 982 | 0 | above:812, r_has:170 |
| has_by_acc | 800 | 64 | r_has:800 |
| limit_by_val | 734 | 0 | r_acc:5, r_adds:3, r_candidate:79, r_differ:158, r_has:5, r_lacks:159, r_limit:3, r_missing:79, r_near:82, r_own:3, r_pair:158 |
| vpart_ft | 658 | 0 | r_kmp:149, r_kmw:291, r_mod_part:11, r_mod_part_up:63, r_mod_whole:17, r_mod_whole_up:59, r_t_part:14, r_t_role:33, r_t_whole:19, r_vpart_ft:2 |
| kind_is | 629 | 0 | r_kind:311, r_kmp:86, r_kmw:232 |
| named_by_domain | 585 | 0 | r_named:585 |
| role_whole_to | 405 | 0 | r_kmw:291, r_mod_whole:17, r_mod_whole_up:59, r_t_role:19, r_t_whole:19 |
| kind_self | 403 | 0 | r_kind:281, r_kmp:63, r_kmw:59 |
| mod_whole | 367 | 0 | r_kmw:291, r_mod_whole:17, r_mod_whole_up:59 |
| mod_whole_up_own | 350 | 0 | r_kmw:291, r_mod_whole_up:59 |
| defined_inherit | 345 | 0 | r_defined:345 |
| def_by_extends | 311 | 0 | r_def_back:81, r_def_edge:230 |
| ind_kind_self | 311 | 0 | r_ind_kind:311 |
| mod_whole_up_step | 309 | 0 | r_kmw:267, r_mod_whole_up:42 |
| kpart_inherit | 297 | 0 | r_kpart:297 |
| kmw | 291 | 0 | r_kmw:291 |
| exists_self_same | 281 | 0 | same:281 |
| defined_by_mod_with | 265 | 0 | r_defined:265 |
| limit_by_cmp | 254 | 0 | r_acc:1, r_adds:1, r_candidate:7, r_differ:68, r_has:1, r_lacks:65, r_limit:1, r_missing:7, r_near:34, r_own:1, r_pair:68 |
| role_part_from | 251 | 0 | r_kmp:149, r_mod_part:11, r_mod_part_up:63, r_t_part:14, r_t_role:14 |
| kpart_by_mod_from | 250 | 0 | r_kpart:250 |
| root_kind | 249 | 0 | r_placed:233, r_root:16 |
| placed_root | 233 | 0 | r_placed:233 |
| inherit_to_own | 230 | 0 | r_below:18, r_end_to:44, r_isverb:44, r_kind_up:15, r_overlap:36, r_placed:29, r_two_ends:44 |
| kpart_by_mod_to | 229 | 0 | r_kpart:229 |
| mod_part | 223 | 0 | r_kmp:149, r_mod_part:11, r_mod_part_up:63 |
| mod_part_up_own | 212 | 0 | r_kmp:149, r_mod_part_up:63 |
| entail_by_with | 207 | 35 | r_entail:61, r_has:146 |
| kpart_transitive | 206 | 0 | r_kpart:206 |
| adds | 200 | 0 | r_adds:200 |
| mod_part_up_step | 190 | 0 | r_kmp:138, r_mod_part_up:52 |
| def_by_mod | 189 | 0 | r_def_back:70, r_def_edge:119 |
| op_of_up | 188 | 0 | r_op_of:188 |
| has_by_depth | 170 | 0 | r_has:170 |
| op_of_self | 164 | 0 | r_op_of:164 |
| kmp | 149 | 0 | r_kmp:149 |
| has_by_entail | 146 | 35 | r_has:146 |
| mod_differ_left | 118 | 0 | r_mod_differ:118 |
| mod_differ_right | 118 | 0 | r_mod_differ:118 |
| def_back_start | 92 | 0 | r_def_back:92 |
| mod_lacks_extends | 89 | 0 | r_mod_differ:56, r_mod_lacks:33 |
| def_back_step | 88 | 0 | r_def_back:88 |
| kind_up_by_form_to | 87 | 0 | r_below:18, r_kind_up:15, r_overlap:36, r_placed:18 |
| mod_lacks_neg | 84 | 0 | r_mod_differ:12, r_mod_lacks:72 |
| defined_by_mod | 83 | 0 | r_defined:83 |
| deep_end | 82 | 82 | r_deep_end:82 |
| def_neg_mod | 73 | 0 | r_def_back:70, r_def_neg:3 |
| own_by_to | 72 | 0 | r_acc:26, r_adds:3, r_has:26, r_own:17 |
| own_by_from | 66 | 1 | r_acc:24, r_adds:1, r_has:24, r_own:17 |
| differ_left | 63 | 0 | r_differ:63 |
| differ_right | 63 | 0 | r_differ:63 |
| placed_by_parent | 55 | 0 | r_placed:55 |
| mod_lacks_at | 53 | 0 | r_mod_differ:20, r_mod_lacks:33 |
| two_ends_by_ends | 44 | 0 | r_two_ends:44 |
| isverb | 44 | 0 | r_isverb:44 |
| shallow_ends | 40 | 0 | r_shallow:40 |
| placed_by_form | 32 | 0 | r_placed:32 |
| named_content | 32 | 0 | r_named_content:32 |
| verb_by_holds | 31 | 222 | r_verb:31 |
| def_by_with | 24 | 0 | r_def_edge:24 |
| qualified_by_at | 23 | 105 | r_lacks:10, r_qualified:13 |
| def_neg_with | 23 | 0 | r_def_back:22, r_def_neg:1 |
| inherit_new_kind_own | 22 | 0 | r_end_new_kind:10, r_t_part:1, r_t_role:1, r_ternary:10 |
| visible_trans | 19 | 0 | r_candidate:5, r_missing:5, r_visible:9 |
| role_any_whole | 19 | 0 | r_t_role:19 |
| own_by_new_kind | 18 | 0 | r_acc:6, r_has:6, r_own:6 |
| role_any_part | 15 | 0 | r_t_role:15 |
| kdep_by_mod | 15 | 0 | r_kdep:15 |
| verb_by_pre | 12 | 0 | r_verb:12 |
| placed_by_mod_to | 11 | 0 | r_placed:11 |
| qualified_by_neg | 11 | 0 | r_qualified:11 |
| ternary_verb | 10 | 0 | r_ternary:10 |
| verb_inherit | 9 | 222 | r_verb:9 |
| inherit_from | 7 | 0 | r_end_from:2, r_isverb:2, r_kind_up:1, r_two_ends:2 |
| kdep_inherit | 7 | 0 | r_kdep:7 |
| mod_lacks_quant | 4 | 0 | r_mod_differ:2, r_mod_lacks:2 |
| inherit_to | 3 | 0 | r_end_to:1, r_isverb:1, r_two_ends:1 |
| vpart_fn | 3 | 0 | r_t_part:1, r_t_role:1, r_vpart_fn:1 |
| role_part_from_new | 2 | 0 | r_t_part:1, r_t_role:1 |
| placed_by_mod_from | 1 | 0 | r_placed:1 |
| qualified_by_quant | 1 | 1 | r_qualified:1 |
| vpart_tn | 1 | 0 | r_vpart_tn:1 |
| vpart_nf | 1 | 0 | r_vpart_nf:1 |
| vpart_nt | 1 | 0 | r_vpart_nt:1 |

### 文が変わらなかった規則
above_by_fact, after_transitive, closed_by_op, closed_op_by_mod, closed_verb, collected_kind, deep_end_ind, defined_by_fact_from, defined_by_fact_new, defined_by_fact_to, entail_by_axis, entail_by_axis_step, in_by_collect, in_inherit, in_op, inherit_new_kind, kdep_by_depend_fact, kdep_by_sum, kdep_by_sum_fact_from, kdep_by_sum_fact_to, kdep_transitive, kind_up_by_form_new, kind_up_by_form_new_any, kpart_by_compose_fact, kpart_by_sum_fact_from, kpart_by_sum_fact_to, kpart_by_sum_part, kpart_by_sum_whole, mod_lacks_mod, named_any, own_by_axis, parent_by_is, part_fact, part_transitive, placed_by_mod_new, placed_by_mod_up_from, placed_by_mod_up_new, placed_by_mod_up_to, role_part_to, role_part_to_new, role_whole_from, role_whole_from_new, role_whole_to_new, self_same_exists, shallow_ends_ind, sibling, vpart_tf

