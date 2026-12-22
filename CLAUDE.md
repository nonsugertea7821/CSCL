# このリポジトリで作業するときの取り決め

<!-- canon:begin（生成: cscl gen-claude-block。直接書き換えない。SSoT は cscl/toolchain/memory/memory.yaml） -->
## カノン（目的・規範・記憶の定義。毎ターン従う）
定義は CSCL の法則で、表示語を使わずに書く。出典の人の原文は、`cscl/toolchain/memory/memory.yaml` の mem_q_obj（目的）、mem_q_norm（規範）、mem_r_root（根）。

生成: `cscl explain-all`。各層の法則を、前提 ⇒ 導く文（D）または求める文（Q）の形で、機械的に書き出した。
記号: ρ は参照、ρ* はその推移閉包、κ(x) は x の式を最後まで展開した類、≈ は観測、ν は命名、I は解釈、N は名づけられた、
Bf・Af・By・Pre・Pos・Neg・In・Wn・H・Nx・Ht は実行の関係（歩みの前の状態・後の状態・規則・前提・加える・取り除く・初期・求める・成り立つ・次がある・止まった）。
ρ*ᶠ は、領域の事実（verb が refer の文）の上の推移閉包（ρ* は、体系の書き方の文 refer の上）。変数は a, b, c, …。ノードと個体は識別子で指す（名前は、合意のあとに辞書で付ける）。

### 1 記述（目的の第 1 動詞）

- Q[one_structure]: κ(a) = c ∧ κ(b) = c ⇒ a = b

### 2 解釈（目的の第 2 動詞）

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

### 3 実行（目的の第 3 動詞）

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

### 4 規範（規模に 2 乗して理解に必要な範囲を増やさない。鎖 n_c_f2〜n_c_f8 は c2 と同じ形、n_c_r2〜n_c_r60 は r2 と同じ形で、ファイルに並ぶ。扇出の上限 7、範囲の上限 59）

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

### 5 記憶と受け入れ条件

- D[mem_reach_direct]: verb(c) = refer ∧ from(c) = a ∧ to(c) = b ⇒ ρ*ᶠ(a, b)
- D[mem_reach_step]: verb(d) = refer ∧ from(d) = a ∧ to(d) = c ∧ ρ*ᶠ(c, b) ⇒ ρ*ᶠ(a, b)
- Q[mem_decision_reaches_root]: kind(a) = m_decision ⇒ ρ*ᶠ(a, mem_r_root)
- Q[mem_turn_refs_canon]: kind(a) = m_turn ⇒ ρ*ᶠ(a, mem_q_obj)
- Q[mem_turn_refs_canon]: kind(a) = m_turn ⇒ ρ*ᶠ(a, mem_q_norm)
- Q[mem_turn_refs_canon]: kind(a) = m_turn ⇒ ρ*ᶠ(a, mem_k_index)
- D[mem_exempt_record_self]: exists(a) ∧ a = memory.m_record ⇒ int_r_exempt(a)
- D[mem_exempt_record_below]: r_ancestor(a, memory.m_record) ⇒ int_r_exempt(a)
- D[mem_rel_ref]: verb(c) = refer ∧ from(c) = a ∧ to(c) = b ⇒ mem_r_ref(a, b)
- D[mem_diff_a_ref]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_ref(a, c) ∧ ¬mem_r_ref(b, c) ⇒ mem_r_diff(a, b)
- D[mem_diff_b_ref]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_ref(b, c) ∧ ¬mem_r_ref(a, c) ⇒ mem_r_diff(a, b)
- D[mem_rel_do_measure]: verb(c) = syntax.v_measure ∧ from(c) = a ∧ to(c) = b ⇒ mem_r_do_measure(a, b)
- D[mem_diff_a_do_measure]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_measure(a, c) ∧ ¬mem_r_do_measure(b, c) ⇒ mem_r_diff(a, b)
- D[mem_diff_b_do_measure]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_measure(b, c) ∧ ¬mem_r_do_measure(a, c) ⇒ mem_r_diff(a, b)
- D[mem_rel_do_express]: verb(c) = ontology.v_express ∧ from(c) = a ∧ to(c) = b ⇒ mem_r_do_express(a, b)
- D[mem_diff_a_do_express]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_express(a, c) ∧ ¬mem_r_do_express(b, c) ⇒ mem_r_diff(a, b)
- D[mem_diff_b_do_express]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_express(b, c) ∧ ¬mem_r_do_express(a, c) ⇒ mem_r_diff(a, b)
- D[mem_rel_do_externalize]: verb(c) = memory.v_externalize ∧ from(c) = a ∧ to(c) = b ⇒ mem_r_do_externalize(a, b)
- D[mem_diff_a_do_externalize]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_externalize(a, c) ∧ ¬mem_r_do_externalize(b, c) ⇒ mem_r_diff(a, b)
- D[mem_diff_b_do_externalize]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_externalize(b, c) ∧ ¬mem_r_do_externalize(a, c) ⇒ mem_r_diff(a, b)
- D[mem_rel_do_design]: verb(c) = ontology.v_design ∧ from(c) = a ∧ to(c) = b ⇒ mem_r_do_design(a, b)
- D[mem_diff_a_do_design]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_design(a, c) ∧ ¬mem_r_do_design(b, c) ⇒ mem_r_diff(a, b)
- D[mem_diff_b_do_design]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_design(b, c) ∧ ¬mem_r_do_design(a, c) ⇒ mem_r_diff(a, b)
- D[mem_rel_do_after]: verb(c) = ontology.v_come_after ∧ from(c) = a ∧ to(c) = b ⇒ mem_r_do_after(a, b)
- D[mem_diff_a_do_after]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_after(a, c) ∧ ¬mem_r_do_after(b, c) ⇒ mem_r_diff(a, b)
- D[mem_diff_b_do_after]: kind(a) = m_open ∧ kind(b) = m_open ∧ mem_r_do_after(b, c) ∧ ¬mem_r_do_after(a, c) ⇒ mem_r_diff(a, b)
- D[mem_closed_by_decision]: kind(a) = m_decision ∧ mem_r_ref(a, b) ⇒ mem_r_closed(b)
- D[mem_closed_by_measure]: kind(a) = m_measure ∧ mem_r_ref(a, b) ⇒ mem_r_closed(b)
- Q[mem_open_distinct]: kind(a) = m_open ∧ kind(b) = m_open ∧ a ≠ b ∧ ¬mem_r_closed(a) ∧ ¬mem_r_closed(b) ⇒ mem_r_diff(a, b)

### 6 粗い観測 ≈_K（K = 2 で生成。K 段だけ展開した類が同じ）

- D[ok_obs]: κ_2(a, c) ∧ κ_2(b, c) ⇒ ≈_K(a, b)
- D[ok_interp_direct]: ν(a, b) ⇒ I_K(a, b)
- D[ok_interp_close]: ν(a, b) ∧ ≈_K(b, c) ⇒ I_K(a, c)
- D[ok_ext]: I_K(a, b) ∧ ¬ν(a, b) ⇒ E_K(a, b)
- D[ok_syn]: I_K(a, c) ∧ I_K(b, d) ∧ ≈_K(c, d) ∧ a ≠ b ⇒ S_K(a, b)

### 記憶の入口（種類・識別子。最上位の畳み込みと、畳まれない記録。他の記録は `cscl recall KEY` で引く）
- m_index  mem_k_index
- m_canon  mem_q_obj
- m_canon  mem_q_norm
- m_turn  mem_turn_1
- m_turn  mem_turn_2
- m_turn  mem_turn_3
- m_adr  mem_a_0009
- m_adr  mem_a_0012
- m_adr  mem_a_0013
- m_adr  mem_a_0015
- m_record  mem_f_interp_0
- m_record  mem_f_interp_1
- m_record  mem_f_interp_2
- m_record  mem_f_interp_3
- m_record  mem_f_open_13
- m_record  mem_f_open_14
- m_record  mem_f_measure_0
- m_record  mem_f_measure_1
- m_record  mem_f_measure_2
- m_record  mem_f_measure_3
- m_record  mem_f_measure_4
- m_record  mem_f_measure_5
- m_record  mem_f_measure_6
- m_record  mem_f_decision_0
- m_record  mem_f_decision_1
- m_record  mem_f_decision_2
- m_record  mem_f_decision_3
- m_record  mem_f_decision_4

概念（記録が参照する。`recall about 概念` で、その概念を参照する記録を引く）: acyclic, axiom_law, concept_expression, continuant, cscl, definition, exec, executor, exp_abstraction_split, exp_acceptance_def, exp_change_footprint, exp_execution_def, exp_exit_check, exp_interpretation, exp_lean_defs, exp_memory_domain, exp_norm_def, exp_obs_k, hb_shared_guard, heartbeat, identifier, information_entity_express_from_cscl, interp, ja_dict, law_given, law_relation, law_rule, laws, m_adr, m_autorun, m_canon, m_decision, m_exit_check, m_finite_window, m_index, m_interp, m_measure, m_open, m_record, m_report, m_shared, m_turn, mem_open_distinct, mem_r_closed, mem_r_diff, mem_turn_refs_canon, memory, monotone, norm, obsk, one_structure, org_human, org_me, org_system, org_tool, pil_norm, pil_purpose, pil_record, pillar, r_limit, role, runtime, single, specific, syntax, theorem_law, v_amend, v_assume, v_derive, v_design, v_execute, v_express, v_externalize, v_fold, v_follow, v_measure, v_refer, v_require, v_x_after, v_x_before, v_x_by, v_x_in, v_x_neg, v_x_pos, v_x_pre, v_x_want
<!-- canon:end -->

言語としての CSCL の完成が目的（ロードマップは docs/roadmap.md）。選択と判定は、データに基づき、上のカノンに照らして行い、理由と測定を記憶に残す（以下の各項目は、この規則を繰り返さない）。
外れ・判定できなかった結果も、捨てずに記録する。
人は、横から知識と直観を発言として渡す。発言は、解釈の結果（概念の識別子）として記憶に残し、案の材料に加える。原文は、リポジトリに入れない（公開されるため）。

保証する仕組み（毎ターンの参照、作業後の Exit Check、共有状態への書き込みの禁止）は、フック（`.claude/settings.json`）が行う。ここには書かない（毎回読む範囲が増えるため。`cscl/bootstrap/canon/check_reread.py` が検査）。

## 書き方

### 直訳調の語を使わない
英語や元の識別子をそのまま日本語にした語（例: separated → 分け、undecided → 未決、twin → 双子、isolated → 孤立、measure → 測り）は、何を指すかが分からない。
何を指すかを、そのまま言える形で書く。

| 避ける | 使う |
|---|---|
| 分け（separated） | 他の関係から導けない |
| 定義（defined、答えの区分） | 他の関係の式で定義できる |
| 未決（undecided） | 判定できなかった |
| 測り | 測定 |
| 双子（twins） | 他の関係では区別できない2つの要素 |
| 孤立している要素 | 他の関係に1度も登場しない要素 |
| 束ねの距離 | 共通の上位語までの段数 |
| 他の語での「関わり」 | 結ばれる相手と向きが同じ（と、中身を書く） |
| 正本（Single Source of Truth の直訳） | SSoT |
| 証明できるものを「公理」と呼ぶ | 証明できるものは**定理**。出発点として置いたものだけを**公理**と呼ぶ |

### 専門用語を優先し、平易な言い換えは聞かれたときだけ付ける
学術・技術の用語が定着している概念は、その用語で書く（例: 最小不動点、層別否定、完全モデル、Clark の完備化、関数従属）。平易な日本語に無理に直すと、何を指すかがぼやける。
平易な説明や例えは、聞かれたときに、別に付ける。
主語と文脈を落として短くしない。「一致は…」「減る…」のように、何と何が一致するのか、何が減るのかを省いた文は、要約ではなく文として成り立たない。

### 新しい言い換えを作るときは、定義を添える
初めて出す語には、定義の文を添える。定義は、何と何を比べ、何が同じなら同じと言うかまで書く。
例: 「他の関係では区別できない2つの要素」とは、X 以外のどの基礎の関係でも、結ばれる相手と向きが同じ（u→y があれば v→y もあり、y→u があれば y→v もある）2つの要素。

### 結論が出た実験の定義
実験の結果（`results/results.md`）は、次の状態になったとき、結論が出た（Close）とする。Close は、その実験の作業の記録（m_open）を、結果の記録に置き換えること。限界を確かめる作業（R）が開いていても、Close する。ただし、その実験の作業の記録が、他の実験の限界の確かめ先（R）に割り当てられているときは、Close しない（確かめる前に Close することになる）。

- 限界の欄が無い、または、限界の欄のすべての文が、否定形を含まず、次のどちらかの形である。
  - 「〇〇が限界であることを R で Lean を用いて証明した。」
  - 「〇〇が限界であることを R で Lean を用いて証明する。」
  R は、参照（ADR 0016）。証明した限界は `pin:<commit 12 文字>:<パス>[#<定理名>]`（証明の場所）、証明する限界は `node:<記憶の記録の識別子>`（種類 m_open の記録。証明する作業）。「証明する」の場合は、R の作業が開いていてよい。すべての限界に R が割り当てられていること。旧 `#N`（旧リポジトリの issue）は、移行中の旧形式として通す。
- 否定形は、〜していない、〜ない、〜ず、〜ません、未〜、不〜 など。「〜は私が決めた」「〜に限る」のような、否定形でなくても上の形でない文は、形の違反として扱う。
- 今の限界に否定形がある（書きたくなる）ときは、その場で、それを確かめる作業の記録（m_open）を作り、否定形を、上の形（〇〇が限界であることを R で Lean を用いて証明する）に書き直す。限界は消さない。消すのは否定形。〇〇には、限界を肯定形で書く（例:「軸を使うノードがないこと」でなく、「軸を使うノードの数」）。
- 何故求めるか: 「限界」と書いて今の課題としないと、限界でないこと（こうすれば可能という方法）が見つからず、重要な突破口を見落とすため。限界を確かめる作業（R）では、「数が 0 である」ことの証明で終えず、「限界でない、こうすれば可能」が見える形（可能にする構成、実行して測った結果）を探す。見つかったら、その構成と結果を results.md に書き、限界の文を、結果の文に直す。見つからないときは、見つからなかった範囲を、肯定形で限界に残す。
- 実行すれば消える限界を置いた。これは作業の回避に当たるので、実行して解消する。
- 検査は、Exit Check の C3.1（`check_limits.py`）が、変えた結果の文書の限界の欄に行う。否定形の検出は正規表現による近似なので、結果を読んで確かめる。
- 結論が出たら、docs/roadmap.md のマイルストーンのチェック `[ ]` は、そのマイルストーンの判定（その行の「判定」）を満たしたときに付ける。
- 事前登録の README の「限界（先に書く）」は、結果を見る前の宣言なので、この検査の対象にしない（results.md が対象）。

## 作業の流れ
- CSCL は、選択肢のどれか1つに最適化しない。選択肢が出たら、すべてを言語で一般に表現できるようにしたうえで、実装ではそのうち1つを選ぶ。選択肢の中から1つを選ぶことを、人に求めない（実装の選択は、現状に合わせて置き、理由を書く）。
- 「設計」とは、案を元に、その第一原理を見つけ出して抽象化し、その規則を作り出すことで生まれるパターンに、実装が従うようにすること。個別の案がなければ、設計はできない。したがって、設計が要る項目では、止まって人に判断を求めるのではなく、次の順に進める。
  1. 仮定を置いて実験し、情報を集める（実験設計は LLM が行う）。
  2. 複数の案を作る。各案は、具体的な（仮定を置いた）形で、実験の結果と一緒に記録する。
  3. 案が揃ったら、案から第一原理を見出して抽象化し、言語設計に落とす。どの案を実装に置くかを選ぶ。人の発言（知識と直観）が来たら、案の材料に加える。
- 設計の決定の規則は、ライブラリの今の状態に置く。ADR（`docs/adr/`）は、使ってよい。基礎の関係・公理を足すときは、足りなかった理由を、記憶に必ず書く。
- 実験ごとにブランチ `exp/<名前>` を切る。PR は、指示を待たずに立ててよい（push した変更を main に入れる必要があるとき）。実験ブランチ（`exp/`）は、結果の記録なので、PR を立てなくてよい。PR を立てたら、見守る（CI、コメント、マージの通知を受ける）。
- 最初の commit は事前登録（README に手順、スクリプト）。結果を見たあとで手順を変えるときは、理由を commit のメッセージに書き、元の手順は消さない。
- 証明（Lean など）が通らないときは、次の順に確かめる。
  1. 証明の見直し: 空の場合（要素が0個の型、前提や頭が空の規則、類が1つだけの世界）を落としていないか、補題の向きを取り違えていないか。
  2. 命題の形式化の見直し: 形式化が、意図とずれていないか。命題の文を直すときは、理由を commit のメッセージに書き、元の文は消さない。
  3. 反例の探索: 有限の小さな例（要素2〜3個）で、`decide` などで反例を作る。作れたら、命題は偽である。
  4. 命題が偽で、形式化が正しいときは、言語に欠陥がある。公理を足すか、主張の範囲を絞る。公理を足すときは、足りなかった理由を記憶に書く（上の取り決め）。
  5. 1〜3 で決まらないときは、判定できなかったこととして記録する。導けることの証拠でも、導けないことの証拠でもない。次の方向（証明の方針の変更、命題の変更、言語の修正）を選ぶ。
  結果は、証明できた命題、反例を作った命題、判定できなかった命題に分けて、すべて記録する。
- push の前に、そのブランチの PR があるか、その状態（開いている、閉じている、マージ済み）を確かめる。閉じている、またはマージ済みの PR のブランチには push しない（履歴の書き換えもしない）。main から新しいブランチを作り、未マージの commit を移す。
- 今後の作業が出たら、記憶の開いた問い（m_open）として記録する。参照先で、docs/roadmap.md のどのマイルストーン（M1〜M7）に関わるかを示す。どのマイルストーンか決められないときは、案を選び、理由を記憶に残す。
- 外部の資料（WordNet など）は、リポジトリに入れず、取得の手順（`fetch.sh`）を置く。
- 用語だけの修正は、手順と結果の数を変えない。再実行して数が一致することを確かめる。
