# 目的・規範・記憶・受け入れ条件の定義（表示語を使わない書き出し）

生成: `cscl explain-all`。各層の法則を、前提 ⇒ 導く文（D）または求める文（Q）の形で、機械的に書き出した。
記号: ρ は参照、ρ* はその推移閉包、κ(x) は x の式を最後まで展開した類、≈ は観測、ν は命名、I は解釈、N は名づけられた、
Bf・Af・By・Pre・Pos・Neg・In・Wn・H・Nx・Ht は実行の関係（歩みの前の状態・後の状態・規則・前提・加える・取り除く・初期・求める・成り立つ・次がある・止まった）。
ρ*ᶠ は、領域の事実（verb が refer の文）の上の推移閉包（ρ* は、体系の書き方の文 refer の上）。変数は a, b, c, …。ノードと個体は識別子で指す（名前は、合意のあとに辞書で付ける）。

## 1 記述（目的の第 1 動詞）

- Q[one_structure]: κ(a) = c ∧ κ(b) = c ⇒ a = b

## 2 解釈（目的の第 2 動詞）

- D[int_obs]: κ(a) = c ∧ κ(b) = c ⇒ ≈(a, b)
- D[int_named_by]: verb(c) = refer ∧ from(c) = a ∧ to(c) = b ∧ a ∈ word ⇒ ν(a, b)
- D[int_interp_direct]: ν(a, b) ⇒ I(a, b)
- D[int_interp_close]: ν(a, b) ∧ ≈(b, c) ⇒ I(a, c)
- D[int_named]: I(a, b) ⇒ N(b)
- Q[int_no_polysemy]: I(a, b) ∧ I(a, c) ⇒ ≈(b, c)
- Q[int_no_synonym]: I(a, b) ∧ I(c, d) ∧ ≈(b, d) ⇒ a = c
- Q[int_total]: exists(a) ⇒ N(a)
- D[int_obs_refl]: exists(a) ⇒ ≈(a, a)
- D[int_obs_refl_ind]: a ∈ b ⇒ ≈(a, a)
- Q[int_total_ind]: a ∈ b ∧ ¬int_r_exempt(b) ⇒ N(a)
- Q[int_word_text]: word_text(a, c) ∧ word_text(b, c) ⇒ a = b

## 3 実行（目的の第 3 動詞）

- D[x_base_before]: verb(c) = exec.v_x_before ∧ from(c) = a ∧ to(c) = b ⇒ Bf(a, b)
- D[x_base_after]: verb(c) = exec.v_x_after ∧ from(c) = a ∧ to(c) = b ⇒ Af(a, b)
- D[x_base_by]: verb(c) = exec.v_x_by ∧ from(c) = a ∧ to(c) = b ⇒ By(a, b)
- D[x_base_pre]: verb(c) = exec.v_x_pre ∧ from(c) = a ∧ to(c) = b ⇒ Pre(a, b)
- D[x_base_pos]: verb(c) = exec.v_x_pos ∧ from(c) = a ∧ to(c) = b ⇒ Pos(a, b)
- D[x_base_neg]: verb(c) = exec.v_x_neg ∧ from(c) = a ∧ to(c) = b ⇒ Neg(a, b)
- D[x_base_in]: verb(c) = exec.v_x_in ∧ from(c) = a ∧ to(c) = b ⇒ In(a, b)
- D[x_base_want]: verb(c) = exec.v_x_want ∧ from(c) = a ∧ to(c) = b ⇒ Wn(a, b)
- D[x_init]: In(a, b) ⇒ H(a, b)
- D[x_post]: Af(a, b) ∧ By(a, c) ∧ Pos(c, d) ⇒ H(b, d)
- D[x_frame]: Bf(a, b) ∧ Af(a, c) ∧ By(a, d) ∧ H(b, e) ∧ ¬Neg(d, e) ⇒ H(c, e)
- D[x_next]: Bf(a, b) ⇒ Nx(b)
- D[x_halt]: kind(a) = state ∧ ¬Nx(a) ⇒ Ht(a)
- Q[x_step]: Bf(a, b) ∧ By(a, c) ∧ Pre(c, d) ⇒ H(b, d)
- Q[x_path]: Bf(a, c) ∧ Bf(b, c) ⇒ a = b
- Q[x_function]: Af(a, b) ∧ Af(a, c) ⇒ b = c
- Q[x_expect]: Wn(a, b) ⇒ H(a, b)

## 4 規範（規模に 2 乗して理解に必要な範囲を増やさない。鎖 n_c_f2〜n_c_f8 は c2 と同じ形、n_c_r2〜n_c_r60 は r2 と同じ形で、ファイルに並ぶ。扇出の上限 7、範囲の上限 59）

- D[n_lt_direct]: succ(a, b) ⇒ <(a, b)
- D[n_lt_step]: succ(a, b) ∧ <(b, c) ⇒ <(a, c)
- D[n_reach_direct]: ρ(a, b) ⇒ ρ*(a, b)
- D[n_reach_step]: ρ(a, b) ∧ ρ*(b, c) ⇒ ρ*(a, c)
- D[n_f_c1]: ρ(a, b) ⇒ n_c_f1(a, b)
- D[n_f_c2]: n_c_f1(a, b) ∧ <(b, c) ∧ ρ(a, c) ⇒ n_c_f2(a, c)
- D[n_f_limit]: n_c_f8(a, b) ⇒ ×(a)
- D[n_r_c1]: ρ*(a, b) ⇒ n_c_r1(a, b)
- D[n_r_c2]: n_c_r1(a, b) ∧ <(b, c) ∧ ρ*(a, c) ⇒ n_c_r2(a, c)
- D[n_r_limit]: n_c_r60(a, b) ⇒ ×(a)
- Q[n_nothing_never]: ×(a) ⇒ ok(a)

## 5 記憶と受け入れ条件

- D[mem_reach_direct]: verb(c) = refer ∧ from(c) = a ∧ to(c) = b ⇒ ρ*ᶠ(a, b)
- D[mem_reach_step]: verb(d) = refer ∧ from(d) = a ∧ to(d) = c ∧ ρ*ᶠ(c, b) ⇒ ρ*ᶠ(a, b)
- Q[mem_decision_reaches_root]: kind(a) = m_decision ⇒ ρ*ᶠ(a, mem_r_root)
- Q[mem_turn_refs_canon]: kind(a) = m_turn ⇒ ρ*ᶠ(a, mem_q_obj)
- Q[mem_turn_refs_canon]: kind(a) = m_turn ⇒ ρ*ᶠ(a, mem_q_norm)
- Q[mem_turn_refs_canon]: kind(a) = m_turn ⇒ ρ*ᶠ(a, mem_k_index)
- D[mem_exempt_record_self]: exists(a) ∧ a = memory.m_record ⇒ int_r_exempt(a)
- D[mem_exempt_record_below]: r_ancestor(a, memory.m_record) ⇒ int_r_exempt(a)

## 6 粗い観測 ≈_K（K = 2 で生成。K 段だけ展開した類が同じ）

- D[ok_obs]: κ_2(a, c) ∧ κ_2(b, c) ⇒ ≈_K(a, b)
- D[ok_interp_direct]: ν(a, b) ⇒ I_K(a, b)
- D[ok_interp_close]: ν(a, b) ∧ ≈_K(b, c) ⇒ I_K(a, c)
- D[ok_ext]: I_K(a, b) ∧ ¬ν(a, b) ⇒ E_K(a, b)
- D[ok_syn]: I_K(a, c) ∧ I_K(b, d) ∧ ≈_K(c, d) ∧ a ≠ b ⇒ S_K(a, b)
