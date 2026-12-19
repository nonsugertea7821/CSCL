"""記憶ドメインの記録（種類, 識別子, 参照先）。記録は、自然言語（表示語・本文）を持たない。
記録は、解釈の結果として、概念（領域の個体・ノード）と他の記録を、識別子で参照する。
領域の個体: syntax=記述、interp=解釈、runtime=実行、norm=規範、memory=記憶、obsk=窓（観測の展開の段数 K）。"""
RECORDS = [
 ("m_interp", "mem_q_root", ["mem_r_root", "syntax", "interp"]),
 ("m_interp", "mem_r_root", ["mem_q_root", "obsk", "interp"]),
 ("m_index", "mem_k_index", ["memory"]),
 ("m_canon", "mem_q_obj", ["syntax", "interp", "runtime"]),
 ("m_canon", "mem_q_norm", ["norm"]),
 ("m_interp", "mem_q_adr", ["norm"]),
 ("m_interp", "mem_q_auto", ["mem_q_obj", "mem_q_norm", "mem_k_index"]),
 ("m_interp", "mem_q_free", ["mem_q_obj", "mem_q_norm", "mem_k_index"]),
 ("m_interp", "mem_q_hold", ["mem_q_obj", "mem_q_norm", "mem_k_index"]),
 ("m_interp", "mem_r_obj", ["mem_q_obj", "mem_q_norm", "mem_r_root"]),
 ("m_open", "mem_o_ref_scope", ["memory", "syntax"]),
 ("m_open", "mem_o_ref_detect", ["memory", "runtime"]),
 ("m_open", "mem_o_trichotomy", ["memory", "norm", "interp"]),
 ("m_open", "mem_o_amend", ["memory", "norm", "interp"]),
 ("m_open", "mem_o_exitcheck", ["memory", "runtime"]),
 ("m_measure", "mem_t_count", ["memory", "norm"]),
 ("m_decision", "mem_d_mem", ["mem_q_norm", "mem_q_adr", "mem_t_count", "mem_r_obj", "mem_k_index"]),
 ("m_open", "mem_o_unit", ["mem_q_norm"]),
 ("m_open", "mem_o_claim", ["memory", "interp"]),
 ("m_open", "mem_o_concepts", ["memory", "interp"]),
 ("m_interp", "mem_q_mem", ["memory", "interp", "norm"]),
 ("m_turn", "mem_turn_1", ["mem_q_obj", "mem_q_norm", "mem_k_index"]),
 ("m_turn", "mem_turn_2", ["mem_q_obj", "mem_q_norm", "mem_k_index"]),
 ("m_turn", "mem_turn_3", ["mem_q_obj", "mem_q_norm", "mem_k_index"]),
]
