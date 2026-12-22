# 表示語を辞書だけに置く（ADR 0018 の移行の道具）

1 回だけ実行した移行の道具。結果は、commit と ADR 0018 に残す。再実行する用途はない。

1. `extend_dict.py`: 辞書を、基礎の関係・軸・個体まで広げた（語 293 → 862）。
2. `add_laws.py`: 辞書の法則を、在るもの全体・個体・語の字面の一意に広げた（int_total、int_total_ind、int_obs_refl、int_obs_refl_ind、int_word_text。語と記録の種類は、int_r_exempt の事実で対象外）。
3. `split_words.py`: 同じ字面が 2 つ以上の概念を指していた 6 概念（上位である、依存する、同じである、動詞である、個体の種類）の字面を分けた。辞書の法則 int_no_polysemy が見つけたもの。
4. `remove_display.py`: YAML から display 1262 件と、文法の display を除いた。除いたあとの構造が、元から display だけを除いたものと一致することを、実行時に確かめる。

辞書の生成元だった `experiments/interpretation/build.py` は廃止した。辞書は、これから手で書く。
