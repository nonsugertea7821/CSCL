"""#228 手順 1: unique_names・step・frame・halt を、案 B（文を個体にする）と案 C（動詞の pre・post を個体にする）の形で書いた法則。
README 追加 3 の設計。規則は mini.py の形: (名前, [前提...], [導く文...])。変数は '?'。群の順に、不動点まで閉じる。
文の個体: ('sk', 関係, 端...)。時点: 個体 s0, s1, ...。"""

V = lambda *xs: tuple(xs)

# 群 1: 状態の文を、関係・端で読む（案 B の読み取り）
G1 = [
    ("holds2", [("st", "?s", "?f"), ("fv", "?f", "?R"), ("fa", "?f", 2), ("ff", "?f", "?x"), ("ft", "?f", "?y")], [("holds", "?s", "?R", "?x", "?y")]),
    ("holds1", [("st", "?s", "?f"), ("fv", "?f", "?R"), ("fa", "?f", 1), ("ff", "?f", "?x")], [("holds1", "?s", "?R", "?x")]),
    # 動詞の pre・post の位置の名前を、歩みの束縛で個体に直す（案 C の読み取り）
    ("pre_x", [("sv", "?r", "?v"), ("pre_atom", "?v", "?k"), ("pa_from", "?k", "?P"), ("bd", "?r", "?P", "?x")], [("pax", "?r", "?k", "?x")]),
    ("pre_y", [("sv", "?r", "?v"), ("pre_atom", "?v", "?k"), ("pa_to", "?k", "?P"), ("bd", "?r", "?P", "?y")], [("pay", "?r", "?k", "?y")]),
    ("post_x", [("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_from", "?k", "?P"), ("bd", "?r", "?P", "?x")], [("pox", "?r", "?k", "?x")]),
    ("post_y", [("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_to", "?k", "?P"), ("bd", "?r", "?P", "?y")], [("poy", "?r", "?k", "?y")]),
    # unique_names: 名前が同じ ⇔ same の文（V3。各文の端に反射の文。案 B の形で 2 本）
    ("refl_from", [("st", "?s", "?f"), ("ff", "?f", "?x")], [("same_r", "?x", "?x")]),
    ("refl_to", [("st", "?s", "?f"), ("ft", "?f", "?y")], [("same_r", "?y", "?y")]),
]

# 群 2: pre が破れる歩み（否定の前提を持つ。関係の引数の数ごとに 4 本）
G2 = [
    ("pf_pos2", [("at", "?r", "?s"), ("sv", "?r", "?v"), ("pre_atom", "?v", "?k"), ("pa_ar", "?k", 2), ("pa_pos", "?k"), ("pa_rel", "?k", "?R"),
                 ("pax", "?r", "?k", "?x"), ("pay", "?r", "?k", "?y"), ("not", ("holds", "?s", "?R", "?x", "?y"))], [("pre_fail", "?r"), ("pf_at", "?r", "?k")]),
    ("pf_neg2", [("at", "?r", "?s"), ("sv", "?r", "?v"), ("pre_atom", "?v", "?k"), ("pa_ar", "?k", 2), ("pa_neg", "?k"), ("pa_rel", "?k", "?R"),
                 ("pax", "?r", "?k", "?x"), ("pay", "?r", "?k", "?y"), ("holds", "?s", "?R", "?x", "?y")], [("pre_fail", "?r"), ("pf_at", "?r", "?k")]),
    ("pf_pos1", [("at", "?r", "?s"), ("sv", "?r", "?v"), ("pre_atom", "?v", "?k"), ("pa_ar", "?k", 1), ("pa_pos", "?k"), ("pa_rel", "?k", "?R"),
                 ("pax", "?r", "?k", "?x"), ("not", ("holds1", "?s", "?R", "?x"))], [("pre_fail", "?r"), ("pf_at", "?r", "?k")]),
    ("pf_neg1", [("at", "?r", "?s"), ("sv", "?r", "?v"), ("pre_atom", "?v", "?k"), ("pa_ar", "?k", 1), ("pa_neg", "?k"), ("pa_rel", "?k", "?R"),
                 ("pax", "?r", "?k", "?x"), ("holds1", "?s", "?R", "?x")], [("pre_fail", "?r"), ("pf_at", "?r", "?k")]),
]

# 群 3: 適用できる（step）。歩みの終わりの時点があれば、post の文を足し（導く側に文の個体を作る）、post に出ない文を残す（frame）
G3 = [
    ("applicable", [("at", "?r", "?s"), ("not", ("pre_fail", "?r"))], [("applicable", "?r")]),
]
G4 = [
    ("post_add2", [("applicable", "?r"), ("next", "?r", "?s2"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 2), ("po_pos", "?k"),
                   ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x"), ("poy", "?r", "?k", "?y")],
     [("st", "?s2", ("sk", "?R", "?x", "?y")), ("fv", ("sk", "?R", "?x", "?y"), "?R"), ("fa", ("sk", "?R", "?x", "?y"), 2),
      ("ff", ("sk", "?R", "?x", "?y"), "?x"), ("ft", ("sk", "?R", "?x", "?y"), "?y")]),
    ("post_add1", [("applicable", "?r"), ("next", "?r", "?s2"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 1), ("po_pos", "?k"),
                   ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x")],
     [("st", "?s2", ("sk1", "?R", "?x")), ("fv", ("sk1", "?R", "?x"), "?R"), ("fa", ("sk1", "?R", "?x"), 1), ("ff", ("sk1", "?R", "?x"), "?x")]),
    ("killed2", [("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 2), ("po_neg", "?k"), ("po_rel", "?k", "?R"),
                 ("pox", "?r", "?k", "?x"), ("poy", "?r", "?k", "?y"), ("fv", "?f", "?R"), ("ff", "?f", "?x"), ("ft", "?f", "?y")], [("killed", "?r", "?f")]),
    ("killed1", [("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 1), ("po_neg", "?k"), ("po_rel", "?k", "?R"),
                 ("pox", "?r", "?k", "?x"), ("fv", "?f", "?R"), ("fa", "?f", 1), ("ff", "?f", "?x")], [("killed", "?r", "?f")]),
]
G5 = [
    ("frame", [("applicable", "?r"), ("at", "?r", "?s"), ("next", "?r", "?s2"), ("st", "?s", "?f"), ("not", ("killed", "?r", "?f"))], [("st", "?s2", "?f")]),
]

# 群 6: halt。候補の束縛（cand）は事実として与える。適用できて、状態を変える候補が 1 つでもあれば、halted: true は誤り
G6 = [
    ("changes_add2", [("cand", "?r", "?s"), ("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 2), ("po_pos", "?k"),
                      ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x"), ("poy", "?r", "?k", "?y"), ("not", ("holds", "?s", "?R", "?x", "?y"))], [("changes", "?r")]),
    ("changes_add1", [("cand", "?r", "?s"), ("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 1), ("po_pos", "?k"),
                      ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x"), ("not", ("holds1", "?s", "?R", "?x"))], [("changes", "?r")]),
    ("changes_del2", [("cand", "?r", "?s"), ("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 2), ("po_neg", "?k"),
                      ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x"), ("poy", "?r", "?k", "?y"), ("holds", "?s", "?R", "?x", "?y")], [("changes", "?r")]),
    ("changes_del1", [("cand", "?r", "?s"), ("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 1), ("po_neg", "?k"),
                      ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x"), ("holds1", "?s", "?R", "?x")], [("changes", "?r")]),
    ("some_app", [("cand", "?r", "?s"), ("changes", "?r")], [("some_app", "?s")]),
]
G7 = [
    ("halt_true_wrong", [("halted_claim", "?s", "yes"), ("some_app", "?s")], [("halt_err", "?s")]),
    ("halt_false_wrong", [("halted_claim", "?s", "no"), ("not", ("some_app", "?s"))], [("halt_err", "?s")]),
    ("part_antisymmetric", [("holds", "?s", "part", "?x", "?y"), ("holds", "?s", "part", "?y", "?x"), ("not", ("same_r", "?x", "?y"))], [("viol", "part_antisymmetric", "?x", "?y")]),
]

# 群 8: 法則 no_confusion の位置の候補（#259）。pre が破れる歩みで、ある位置の個体を新しい個体に替えると pre が成り立つ位置。
# 新しい個体には文がないので、その位置を含む pre の文は、否定の文だけが成り立つ。
G8P = [
    ("pmen_from", [("pa_from", "?k", "?P")], [("pmen", "?k", "?P")]),
    ("pmen_to", [("pa_to", "?k", "?P")], [("pmen", "?k", "?P")]),
]
G8A = [
    ("bad_pos", [("sv", "?r", "?v"), ("pre_atom", "?v", "?k2"), ("pmen", "?k2", "?P"), ("pa_pos", "?k2"), ("bd", "?r", "?P", "?x")], [("conf_bad", "?r", "?P")]),
    ("bad_other", [("bd", "?r", "?P", "?x"), ("pf_at", "?r", "?k3"), ("not", ("pmen", "?k3", "?P"))], [("conf_bad", "?r", "?P")]),
]
G8B = [
    ("conf", [("pf_at", "?r", "?k"), ("pmen", "?k", "?P"), ("bd", "?r", "?P", "?x"), ("not", ("conf_bad", "?r", "?P"))], [("conf", "?r", "?P")]),
]

# 群 9: no_confusion の関係の候補 R（#259）。位置 P の個体 b の種類から上へたどった種類 X を `with` に持つ限定 {of: [v_R, from]} を持つ概念 k（位置の種類の下位）と、
# v_R の関係 R。いちばん近い X（下に別の候補の X' がある X を除く）のものだけを残す。
G9A = [
    ("upp_base", [("up", "?x", "?y")], [("upp", "?x", "?y")]),
    ("upp_step", [("up", "?x", "?y"), ("upp", "?y", "?z")], [("upp", "?x", "?z")]),
    ("upr_base", [("upp", "?x", "?y")], [("upr", "?x", "?y")]),
    ("upr_self", [("up", "?x", "?y")], [("upr", "?x", "?x"), ("upr", "?y", "?y")]),
    # 概念の is_a は、すべての親をたどる（種類の上位の列 `up` は、最初の親だけ。実行の検査の ups と同じ）
    ("isa_step", [("par", "?x", "?y"), ("isa", "?y", "?z")], [("isa", "?x", "?z")]),
    ("isa_self", [("par", "?x", "?y")], [("isa", "?x", "?x"), ("isa", "?y", "?y"), ("isa", "?x", "?y")]),
]
G9B = [
    ("cand_R", [("conf", "?r", "?P"), ("bd", "?r", "?P", "?b"), ("indk", "?b", "?bk"), ("upr", "?bk", "?X"), ("mod_with", "?m", "?X"), ("mod_k", "?m", "?k"),
                ("mod_of", "?m", "?vR"), ("holds_rel", "?vR", "?R"), ("sv", "?r", "?v"), ("spot", "?v", "?P", "?kind"), ("isa", "?k", "?kind")],
     [("rcand", "?r", "?P", "?R", "?k", "?X")]),
]
G9C = [
    ("dom", [("rcand", "?r", "?P", "?R", "?k", "?X"), ("rcand", "?r", "?P", "?R2", "?k2", "?X2"), ("upp", "?X2", "?X")], [("dominated", "?r", "?P", "?X")]),
]
G9D = [
    ("confR", [("rcand", "?r", "?P", "?R", "?k", "?X"), ("not", ("dominated", "?r", "?P", "?X"))], [("confR", "?r", "?P", "?R", "?k")]),
]
# 群 10: halt の候補の束縛を列挙する（#259 の 2）。動詞 v と、位置 from・to（・new）の個体の組。個体の種類が位置の種類の下位で、組の中の個体が互いに違う。
# `eq` は個体ごとの反射の文。`not eq(x, y)` は、前の群 G10A の結果だけを読む。
G10A = [
    ("eq_refl", [("indk", "?i", "?k")], [("eq", "?i", "?i"), ("isa", "?k", "?k"), ("isa", "?k", "any")]),
]
G10B = [
    ("cand_ft", [("vplain", "?v"), ("vend_from", "?v", "?A"), ("vend_to", "?v", "?B"), ("final", "?s"),
                 ("indk", "?x", "?kx"), ("isa", "?kx", "?A"), ("indk", "?y", "?ky"), ("isa", "?ky", "?B"), ("not", ("eq", "?x", "?y"))],
     [("cand", ("c", "?v", "?x", "?y"), "?s"), ("at", ("c", "?v", "?x", "?y"), "?s"), ("sv", ("c", "?v", "?x", "?y"), "?v"),
      ("bd", ("c", "?v", "?x", "?y"), "from", "?x"), ("bd", ("c", "?v", "?x", "?y"), "to", "?y")]),
    ("cand_ftn", [("vnew", "?v", "?K"), ("vend_from", "?v", "?A"), ("vend_to", "?v", "?B"), ("final", "?s"),
                  ("indk", "?x", "?kx"), ("isa", "?kx", "?A"), ("indk", "?y", "?ky"), ("isa", "?ky", "?B"), ("indk", "?z", "?kz"), ("isa", "?kz", "?K"),
                  ("not", ("eq", "?x", "?y")), ("not", ("eq", "?x", "?z")), ("not", ("eq", "?y", "?z"))],
     [("cand", ("c", "?v", "?x", "?y", "?z"), "?s"), ("at", ("c", "?v", "?x", "?y", "?z"), "?s"), ("sv", ("c", "?v", "?x", "?y", "?z"), "?v"),
      ("bd", ("c", "?v", "?x", "?y", "?z"), "from", "?x"), ("bd", ("c", "?v", "?x", "?y", "?z"), "to", "?y"), ("bd", ("c", "?v", "?x", "?y", "?z"), "new", "?z")]),
]
GROUPS = [("G1 読み取り・unique_names", G1), ("G2 pre が破れる", G2), ("G3 適用できる", G3), ("G4 post の文を導く・取り消す", G4),
          ("G5 frame", G5), ("G6 halt の準備", G6), ("G7 誤りの報告", G7), ("G8 no_confusion の位置の候補", G8P + G8A + G8B), ("G9 no_confusion の関係の候補 R", G9A + G9B + G9C + G9D), ("G10 halt の候補の束縛", G10A + G10B)]
