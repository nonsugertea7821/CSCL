# 法則の棚卸し

対象は、`cscl/library/*/*.yaml` と `cscl/toolchain/*/*.yaml` にある `law_rule` 359 個（導く法則 286、求める法則 73）。
分類の元は `cscl gen-lean-laws --survey` の出力で、この表の数と名前はその出力と同じ。
`cscl/generated/structure/structure.yaml` の 226 個は生成物なので、対象の外に置いた。

## 結論

- 359 個すべてを、`rebuild/Law.lean` の形（前提の並び → 頭）のデータとして `rebuild/Laws.lean` に書けた。
- 「かつ」「ある」「でない」と反復の閉包で、入力の関係から頭まで書けるのは 284 個（a・b・c）。残る 75 個（d）は、数・順序・構造の類・文字列に頼る。
- d のうち個数の 3 個と数え上げの列 68 個は、「ある」と「異なる」（≠）に書き直せる。本当に外に残るのは、構造の類を読む 3 個と、文字列の同一を読む 1 個で、どちらも読む側の法則は素の規則であり、外にあるのは入力の関係の作り方。
- 等号（`same`）は、どの分類でも評価器に組み込みの関係として使う。
- `self_same_exists`（x = x ⇒ x が在る）は、変数を束縛する文を欠く。Rust の評価器では一度も発火せず、Lean では証明付きの評価器の対象から外した。残る 358 個が対象。

## 分類

重なりは d > c > b > a の順に 1 つへ割り当てた。

| 類 | 数 | 中身 |
|---|---|---|
| a. 「かつ」と「ある」だけ | 178 | 下の一覧 |
| b. 否定か ≠ が要る | 75 | すべて層に分かれる |
| c. 再帰が要る | 31 | うち 12 個は否定も使い、層に分かれる |
| d. 外のものが要る | 75 | 個数 3、順序による数え上げ 68、構造の類 3、文字列 1 |

重なりを許した数は、否定の前提 73、≠ の前提 8、否定の要求 15、再帰 32、個数の限定 3、頭が 2 つ以上 5。
層は 0・1・2 の 3 段で足りる。否定を通る循環は 0 個（Lean の `laws_layered` で証明した）。
求める法則は、肯定の頭でも「前提が成り立ち、頭が成り立つことを欠く組が 0 個」という否定を、いちばん外で 1 回使う。

### b. 否定か ≠ が要る（75）

- 前提の否定: parent_by_is, kind_up_by_form_new_any, mod_with_fits_from, mod_with_fits_to, adds, concept_kind, root_kind, placed_deduced, deny_below_same, deny_above_same, deny_below_with, deny_below_all, deny_above_with, deny_above_all, lacks, mod_lacks_with, mod_lacks_neg, mod_lacks_quant, mod_lacks_at, mod_lacks_extends, mod_lacks_mod, specific_candidate, shallow_ends, shallow_ends_ind, entail_by_with, specific_missing, role_part_from, role_part_to, role_whole_from, role_whole_to, mod_part, mod_whole, defined_by_mod, defined_by_mod_with, kpart_by_mod_from, kpart_by_mod_to, kpart_by_sum_part, kpart_by_sum_whole, kdep_by_mod, kdep_by_sum, closed_under_mod, closed_under_mod_back, closed_under_mod_some, op_defined, closed_op_by_mod, x_halt, mem_diff_a_*（6）, mem_diff_b_*（6）, mem_open_distinct, ok_ext, int_total_ind
- ≠ だけ: sibling, one_mod, truth_only, named_mod_share, ok_syn
- 否定が頭だけにある: after_asymmetric, acyclic, mod_new_no_with, parents_unordered, above_asymmetric, part_dir_part, part_dir_whole, stratified_rule, collection_level

### c. 再帰が要る（31）

- 否定を使う 12: inherit_from, inherit_to, inherit_new_kind, placed_by_mod_from, placed_by_mod_to, placed_by_mod_new, placed_by_mod_up_from, placed_by_mod_up_to, placed_by_mod_up_new, placed_by_form, placed_by_parent, x_frame
- 肯定だけの 19: part_transitive, after_transitive, ancestor_by_step, below_by_is, below_by_step, verb_inherit, entail_by_axis_step, visible_trans, mod_part_up_step, mod_whole_up_step, def_back_step, in_inherit, defined_inherit, kdep_inherit, kdep_transitive, kpart_transitive, kpart_inherit, n_reach_step, mem_reach_step

### d. 外のものが要る（75）

- 個数の限定（3）: deep_end, deep_end_ind, has_by_depth。どれも「2 より多い」で、「異なる 3 つがある」と同じ（Lean の `atLeast_three` で証明した）。has_by_depth は、`at` の中身の YAML の文字列とも比べる。
- 識別子の順序による数え上げ（68）: n_lt_direct, n_lt_step, n_f_c2〜n_f_c8（7）, n_r_c2〜n_r_c60（59）。順序 `n_succ` は、識別子の文字列の並べ替えから Rust が作る。
- 構造の類（3）: one_structure, int_obs, ok_obs。
- 文字列の同一（1）: int_word_text。

### a. 「かつ」と「ある」だけ（178）

- ontology: exists_self_same, self_same_exists, part_antisymmetric, depend_end_exists, involve_end_exists
- syntax: parent_by_extends, ancestor_by_parent, inherit_from_own, inherit_to_own, inherit_new_kind_own, kind_up_by_parent, kind_up_by_form_from, kind_up_by_form_to, kind_up_by_form_new, below_self, below_any, is_from_with_concept, two_ends_by_ends, verb_ref_with_verb_from, verb_ref_with_verb_to, overlap_down, overlap_up, mod_fits_from, mod_fits_to, named_by_domain, named_any, mod_with_named, one_spelling, narrow_from, narrow_to, limit_by_mod, limit_by_val, limit_by_cmp, single, own_by_limit, own_by_from, own_by_to, own_by_new_kind, own_by_axis, acc_own, acc_ancestor, verb_by_holds, verb_by_pre, placed_root, monotone, has_with, sees, pair_near, pair_back, mod_differ_left, mod_differ_right, one_form, differ_left, differ_right, one_name, qualified_by_neg, qualified_by_quant, qualified_by_at, same_slot, entail_by_axis, at_axis, above_by_ancestor, above_by_fact, above_is_ancestor, above_transitive, has_by_acc, has_by_entail, specific, visible_self, visible_use, layered, truth_two, named_content, named_mod_use, vpart_ft, vpart_tf, vpart_fn, vpart_tn, vpart_nf, vpart_nt, role_part_from_new, role_part_to_new, role_whole_from_new, role_whole_to_new, mod_part_up_own, mod_whole_up_own, kind_is, kind_self, part_fact, kmp, kmw, role_any_part, role_any_whole, isverb, world_unique, world_rule, def_by_extends, def_by_with, def_by_mod, def_neg_with, def_neg_mod, def_back_start, in_by_collect, ind_kind_self, ind_kind_step, ternary_verb, op_of_self, op_of_up, collected_kind, defined_by_fact_from, defined_by_fact_to, defined_by_fact_new
- std: kpart_by_sum_fact_from, kpart_by_sum_fact_to, kdep_by_sum_fact_from, kdep_by_sum_fact_to, kpart_by_compose_fact, kdep_by_depend_fact, kdep_antisymmetric, kpart_antisymmetric, closed_under, closed_under_back, closed_under_new, closed_under_some, closed_has_op, closed_op_ternary, closed_by_op, closed_verb, in_op
- exec: x_base_before, x_base_after, x_base_by, x_base_pre, x_base_pos, x_base_neg, x_base_in, x_base_want, x_init, x_post, x_next, x_step, x_path, x_function, x_expect
- norm: n_reach_direct, n_f_c1, n_f_limit, n_r_c1, n_r_limit, n_nothing_never
- memory: mem_reach_direct, mem_turn_refs_canon, mem_decision_reaches_root, mem_exempt_record_self, mem_exempt_record_below, mem_rel_*（6）, mem_closed_by_decision, mem_closed_by_measure
- heartbeat: hb_verified_pre, hb_shared_guard
- obsk: ok_interp_direct, ok_interp_close
- ja_dict: dict_exempt_word_self, dict_exempt_word_below
- interp: int_named_by, int_interp_direct, int_interp_close, int_named, int_no_polysemy, int_no_synonym, int_total, int_obs_refl, int_obs_refl_ind

## 法則が導かずに読む関係（42）

作る場所を書いた行のほかは、`tc_o.rs` の `Ontology::syntax_facts` が作る。

| 作り方 | 関係 | 外にある計算 |
|---|---|---|
| YAML の欄の写し | extends, from, to, new, new_kind, axis, of, form, position, with, neg, holds, pre, value, v_use | 欄を読むだけ。限定（mod）の側の識別子は下の行の文字列 |
| 中身の文字列を識別子にする | mod, mod_content, mod_by_name, val, cmp, at, quant | YAML の書き出し（`dump`）。同じ文字列なら同じもの、という同一の判定 |
| 名前の解決 | is, domain, law_domain, refer, r_written, presume, fact_verb, fact_from, fact_to | `tc.rs` の `scope_of`・`qn_raw_s`、`tc_o.rs` の `resolve`・`refs`・`presumed_worlds`。使う領域を近い順にたどる |
| 動詞の状態の継承 | part_of_verb, part_from, part_to | `end_v`。上位をたどる再帰を Rust で行う |
| 法則そのものの読み | assume_neg | 否定の前提を持つ法則の印 |
| 識別子の順序 | n_succ | 文字列の並べ替えの隣どうし |
| 構造の類 | sig_class, sig_class_r2 | `tc_ont.rs` の `sig_classes`。類の分割を、数が増えなくなるまで細かくする |
| 語の文字列 | word_text | 語の `val.text` |
| 実行の世界だけが渡す | depend, involve | `tc_run.rs` の `Machine::check_laws` |
| 渡す所が 0 | n_r_ok | 「成り立つことが 0 回の関係」を偽の代わりに使う |

- `exists` は、導く法則（self_same_exists）と入力の両方を持つ。`part`・`after` も、実行の世界が入力として渡す。
- `same` は `eval.rs` の `matches` に組み込み。`exists_self_same` が導く `same` の文を読む所は 0。
- 偽の書き方は 2 通りある。`n_r_ok(a)` を求める形（n_nothing_never）と、`a ≠ a` を求める形（deny_*_same, deny_*_all）。
- 関係 `new` の文は、今の体系では 0 個。読む 6 個の法則（defined_by_fact_new, kpart_by_sum_fact_*, kdep_by_sum_fact_*, closed_under_new）は、今は空振りする。

### 構造の類を規則で書くとき

「2 つのノードの式が異なる」を最小不動点で書くと、辞書の側は「ある鍵で値が異なる」で足りる。
並びの側は「一方の要素で、他方のどの要素とも異なるものがある」となり、再帰の中に「すべての」が入る。
これは「でない・ある・でない」を再帰の中で使う形で、否定の数が偶数なので最小不動点は定まるが、層に分けた規則の外にある。
同じ要素が重なる並びでは、個数も要る。`structure.yaml` の 226 個は、段数と高さを固定（K=4、H=5）して層に開いた写し。

## 同じ形の写しと、置き換える 1 つの法則

事実の形が `from` と `to` の 2 項なので、位置や動詞を変数にできず、その数だけ法則を写している。3 項の関係を許せば、次のように畳める。

| 写し | 数 | 置き換え |
|---|---|---|
| n_f_c1〜8, n_f_limit, n_r_c1〜60, n_r_limit, n_lt_direct, n_lt_step | 72 → 2 | refer(a, _) が 8 個以上 ⇒ never(a)。reach(a, _) が 60 個以上 ⇒ never(a)。`n_succ` も要らなくなる |
| x_base_*（8）, mem_rel_*（6）, mem_reach_direct の前提 | 14 → 1 | fact_verb(t, v) ∧ fact_from(t, a) ∧ fact_to(t, b) ⇒ said(v, a, b) |
| mem_diff_a_*, mem_diff_b_* | 12 → 2 | open(a) ∧ open(b) ∧ compared(v) ∧ said(v, a, c) ∧ ¬said(v, b, c) ⇒ diff(a, b)。diff は対称 |
| mod_lacks_* | 6 → 1 | same_slot(a, b) ∧ slot(k, b, x) ∧ ¬slot(k, a, x) ⇒ lacks(a, b) |
| inherit_*（own と段、3 つの位置） | 6 → 2 | own_end(p, a, b) ⇒ end(p, a, b)。extends(a, c) ∧ end(p, c, b) ∧ ¬own_end(p, a, _) ⇒ end(p, a, b) |
| kind_up_by_form_from, _to, _new | 3 → 1 | form(a, c) ∧ position(a, p) ∧ end(p, c, b) ⇒ kind_up(a, b) |
| placed_by_mod_*, placed_by_mod_up_* | 6 → 2 | 同じく位置 p を変数にする |
| vpart_* | 6 → 1 | 位置の組 (p, q) を変数にする |
| role_part_*, role_whole_* | 8 → 2 | 位置の組と「相手の位置」の表を使う |
| own_by_from, _to, _new_kind / defined_by_fact_* / closed_under, _back, _new | 9 → 3 | 位置 p を変数にする |
| verb_ref_with_verb_*, mod_fits_*, mod_with_fits_*, narrow_* | 8 → 4 | 位置 p と「反対の位置」の表を使う |
| deny_below_*, deny_above_* | 6 → 2 | 上下を入れ替えた対。*_same は、同じものどうしの r_below を認めれば *_with に入る |
| qualified_by_* | 3 → 1 | slot(k, a, _) ∧ qualifier(k) ⇒ qualified(a) |
| mem_exempt_record_*, dict_exempt_word_* | 4 → 1 | exempt_root(r) ∧ below(a, r) ⇒ exempt(a) |
| int_obs, int_interp_* と ok_obs, ok_interp_* | 6 → 3 | 見分ける段数 k を変数にする |
| 推移（part, after, kpart, kdep, visible の 5）と、直接・段の組（ancestor, entail_by_axis, n_reach, mem_reach の 8） | 13 → 1 | 反復の閉包 R⁺ を演算として持つ |
| *_antisymmetric（3）, *_asymmetric（2） | 5 → 2 | 関係 R を変数にする |

写しの組は `--survey` の「same shape」（関係の名と定数を番号に置いた形が同じ法則）を手で読み、意味の近いものを選んだ。置き換えが同じ結果になることの証明は、これからの仕事。

## Lean で確かめたこと

- `eval_iff`: 層ごとの最小不動点の意味 `Model` と、評価器 `eval` の結果が、任意の有限の事実で一致する（健全・完全・停止。否定と個数を含む）。
- `violations_iff`: 違反の一覧が空であることと、求める法則が満たされることが同じ。
- `model_is_model`: 層の順が正しければ、最後の世界がすべての規則を満たす。
- `laws_eval`・`laws_checked`: 上の 2 つを、実際の 358 個の法則に当てはめた形。
- `rebuild/ExecCheck.lean`: Rust の評価器との照合。実行の法則 17 個と、それが読む関係を導く 6 個は、導いた文の集合が同じで、事実を 1 つずつ抜いた 68 の世界でも導いた文の数と違反が同じ。358 個すべてを実行の語についての事実に当てた場合も、関係ごとの数と違反の数が同じ。

## 確かめ方

```
cscl gen-lean-laws            # Laws.lean と ExecCheck.lean を書き出す（--check は差を調べる）
cd rebuild; D=$(mktemp -d)
lean -o $D/Law.olean Law.lean
LEAN_PATH=$D lean -o $D/Laws.olean Laws.lean
LEAN_PATH=$D lean ExecCheck.lean   # 約 2 分
```
