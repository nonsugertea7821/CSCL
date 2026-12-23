---
name: cscl-canon
description: CSCL canon
keep-coding-instructions: true
---

# CSCL canon

### syntax

- v_require[one_structure]: sig_class(a) = c ∧ sig_class(b) = c ⇒ a = b

### interp

- v_derive[int_obs]: sig_class(a) = c ∧ sig_class(b) = c ⇒ int_r_obs(a, b)
- v_derive[int_named_by]: fact_verb(c) = syntax.v_refer ∧ fact_from(c) = a ∧ fact_to(c) = b ∧ a ∈ word ⇒ int_r_named_by(a, b)
- v_derive[int_interp_direct]: int_r_named_by(a, b) ⇒ int_r_interp(a, b)
- v_derive[int_interp_close]: int_r_named_by(a, b) ∧ int_r_obs(b, c) ⇒ int_r_interp(a, c)
- v_derive[int_named]: int_r_interp(a, b) ⇒ int_r_named(b)
- v_require[int_no_polysemy]: int_r_interp(a, b) ∧ int_r_interp(a, c) ⇒ int_r_obs(b, c)
- v_require[int_no_synonym]: int_r_interp(a, b) ∧ int_r_interp(c, d) ∧ int_r_obs(b, d) ⇒ a = c
- v_require[int_total]: exists(a) ⇒ int_r_named(a)
- v_derive[int_obs_refl]: exists(a) ⇒ int_r_obs(a, a)
- v_derive[int_obs_refl_ind]: a ∈ b ⇒ int_r_obs(a, a)
- v_require[int_total_ind]: a ∈ b ∧ ¬int_r_exempt(b) ⇒ int_r_named(a)
- v_require[int_word_text]: word_text(a, c) ∧ word_text(b, c) ⇒ a = b

### exec

- v_derive[x_base_before]: fact_verb(c) = exec.v_x_before ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_before(a, b)
- v_derive[x_base_after]: fact_verb(c) = exec.v_x_after ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_after(a, b)
- v_derive[x_base_by]: fact_verb(c) = exec.v_x_by ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_by(a, b)
- v_derive[x_base_pre]: fact_verb(c) = exec.v_x_pre ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_pre(a, b)
- v_derive[x_base_pos]: fact_verb(c) = exec.v_x_pos ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_pos(a, b)
- v_derive[x_base_neg]: fact_verb(c) = exec.v_x_neg ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_neg(a, b)
- v_derive[x_base_in]: fact_verb(c) = exec.v_x_in ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_in(a, b)
- v_derive[x_base_want]: fact_verb(c) = exec.v_x_want ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ x_r_want(a, b)
- v_derive[x_init]: x_r_in(a, b) ⇒ x_r_holds(a, b)
- v_derive[x_post]: x_r_after(a, b) ∧ x_r_by(a, c) ∧ x_r_pos(c, d) ⇒ x_r_holds(b, d)
- v_derive[x_frame]: x_r_before(a, b) ∧ x_r_after(a, c) ∧ x_r_by(a, d) ∧ x_r_holds(b, e) ∧ ¬x_r_neg(d, e) ⇒ x_r_holds(c, e)
- v_derive[x_next]: x_r_before(a, b) ⇒ x_r_has_next(b)
- v_derive[x_halt]: r_ind_kind(a) = state ∧ ¬x_r_has_next(a) ⇒ x_r_halted(a)
- v_require[x_step]: x_r_before(a, b) ∧ x_r_by(a, c) ∧ x_r_pre(c, d) ⇒ x_r_holds(b, d)
- v_require[x_path]: x_r_before(a, c) ∧ x_r_before(b, c) ⇒ a = b
- v_require[x_function]: x_r_after(a, b) ∧ x_r_after(a, c) ⇒ b = c
- v_require[x_expect]: x_r_want(a, b) ⇒ x_r_holds(a, b)

### norm

- v_derive[n_lt_direct]: n_succ(a, b) ⇒ n_r_lt(a, b)
- v_derive[n_lt_step]: n_succ(a, b) ∧ n_r_lt(b, c) ⇒ n_r_lt(a, c)
- v_derive[n_reach_direct]: refer(a, b) ⇒ n_r_reach(a, b)
- v_derive[n_reach_step]: refer(a, b) ∧ n_r_reach(b, c) ⇒ n_r_reach(a, c)
- v_derive[n_f_c1]: refer(a, b) ⇒ n_c_f1(a, b)
- v_derive[n_f_c2]: n_c_f1(a, b) ∧ n_r_lt(b, c) ∧ refer(a, c) ⇒ n_c_f2(a, c)
- v_derive[n_f_limit]: n_c_f8(a, b) ⇒ n_r_never(a)
- v_derive[n_r_c1]: n_r_reach(a, b) ⇒ n_c_r1(a, b)
- v_derive[n_r_c2]: n_c_r1(a, b) ∧ n_r_lt(b, c) ∧ n_r_reach(a, c) ⇒ n_c_r2(a, c)
- v_derive[n_r_limit]: n_c_r60(a, b) ⇒ n_r_never(a)
- v_require[n_nothing_never]: n_r_never(a) ⇒ n_r_ok(a)
- n_f_c3..n_f_c8 ≅ n_f_c2
- n_r_c3..n_r_c60 ≅ n_r_c2

### memory

- v_derive[mem_reach_direct]: fact_verb(c) = syntax.v_refer ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_reach(a, b)
- v_derive[mem_reach_step]: fact_verb(d) = syntax.v_refer ∧ fact_from(d) = a ∧ fact_to(d) = c ∧ mem_r_reach(c, b) ⇒ mem_r_reach(a, b)
- v_require[mem_decision_reaches_root]: r_ind_kind(a) = m_decision ⇒ mem_r_reach(a, mem_r_root)
- v_require[mem_turn_refs_canon]: r_ind_kind(a) = m_turn ⇒ mem_r_reach(a, mem_q_obj)
- v_require[mem_turn_refs_canon]: r_ind_kind(a) = m_turn ⇒ mem_r_reach(a, mem_q_norm)
- v_require[mem_turn_refs_canon]: r_ind_kind(a) = m_turn ⇒ mem_r_reach(a, mem_k_index)
- v_derive[mem_exempt_record_self]: exists(a) ∧ a = memory.m_record ⇒ int_r_exempt(a)
- v_derive[mem_exempt_record_below]: r_ancestor(a, memory.m_record) ⇒ int_r_exempt(a)
- v_derive[mem_rel_ref]: fact_verb(c) = syntax.v_refer ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_ref(a, b)
- v_derive[mem_diff_a_ref]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_ref(a, c) ∧ ¬mem_r_ref(b, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_diff_b_ref]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_ref(b, c) ∧ ¬mem_r_ref(a, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_rel_do_measure]: fact_verb(c) = syntax.v_measure ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_do_measure(a, b)
- v_derive[mem_diff_a_do_measure]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_measure(a, c) ∧ ¬mem_r_do_measure(b, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_diff_b_do_measure]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_measure(b, c) ∧ ¬mem_r_do_measure(a, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_rel_do_express]: fact_verb(c) = ontology.v_express ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_do_express(a, b)
- v_derive[mem_diff_a_do_express]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_express(a, c) ∧ ¬mem_r_do_express(b, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_diff_b_do_express]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_express(b, c) ∧ ¬mem_r_do_express(a, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_rel_do_externalize]: fact_verb(c) = memory.v_externalize ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_do_externalize(a, b)
- v_derive[mem_diff_a_do_externalize]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_externalize(a, c) ∧ ¬mem_r_do_externalize(b, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_diff_b_do_externalize]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_externalize(b, c) ∧ ¬mem_r_do_externalize(a, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_rel_do_design]: fact_verb(c) = ontology.v_design ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_do_design(a, b)
- v_derive[mem_diff_a_do_design]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_design(a, c) ∧ ¬mem_r_do_design(b, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_diff_b_do_design]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_design(b, c) ∧ ¬mem_r_do_design(a, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_rel_do_after]: fact_verb(c) = ontology.v_come_after ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_do_after(a, b)
- v_derive[mem_diff_a_do_after]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_after(a, c) ∧ ¬mem_r_do_after(b, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_diff_b_do_after]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ mem_r_do_after(b, c) ∧ ¬mem_r_do_after(a, c) ⇒ mem_r_diff(a, b)
- v_derive[mem_closed_by_decision]: r_ind_kind(a) = m_decision ∧ fact_verb(c) = memory.v_close ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_closed(b)
- v_derive[mem_closed_by_measure]: r_ind_kind(a) = m_measure ∧ fact_verb(c) = memory.v_close ∧ fact_from(c) = a ∧ fact_to(c) = b ⇒ mem_r_closed(b)
- v_require[mem_open_distinct]: r_ind_kind(a) = m_open ∧ r_ind_kind(b) = m_open ∧ a ≠ b ∧ ¬mem_r_closed(a) ∧ ¬mem_r_closed(b) ⇒ mem_r_diff(a, b)

### obsk

- v_derive[ok_obs]: sig_class_r2(a, c) ∧ sig_class_r2(b, c) ⇒ ok_r_obs(a, b)
- v_derive[ok_interp_direct]: int_r_named_by(a, b) ⇒ ok_r_interp(a, b)
- v_derive[ok_interp_close]: int_r_named_by(a, b) ∧ ok_r_obs(b, c) ⇒ ok_r_interp(a, c)
- v_derive[ok_ext]: ok_r_interp(a, b) ∧ ¬int_r_named_by(a, b) ⇒ ok_r_ext(a, b)
- v_derive[ok_syn]: ok_r_interp(a, c) ∧ ok_r_interp(b, d) ∧ ok_r_obs(c, d) ∧ a ≠ b ⇒ ok_r_syn(a, b)
