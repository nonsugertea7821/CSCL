"""#259 の 3（README 追加 13）: step・frame を案 A（{R, P}）の形で書く。文の個体を作らず、時点付きの関係 holds(s, R, x, y)・holds1(s, R, x) を直接導く。
群 2・3・6〜10 は laws_bc と同じ規則を使う。"""
import laws_bc as B

_keep = {"pre_x", "pre_y", "post_x", "post_y"}
GA1 = [r for r in B.G1 if r[0] in _keep] + [
    # unique_names の反射: holds の端
    ("refl_from", [("holds", "?s", "?R", "?x", "?y")], [("same_r", "?x", "?x")]),
    ("refl_to", [("holds", "?s", "?R", "?x", "?y")], [("same_r", "?y", "?y")]),
    ("refl_from1", [("holds1", "?s", "?R", "?x")], [("same_r", "?x", "?x")]),
]
GA4 = [
    ("post_add2", [("applicable", "?r"), ("next", "?r", "?s2"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 2), ("po_pos", "?k"),
                   ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x"), ("poy", "?r", "?k", "?y")], [("holds", "?s2", "?R", "?x", "?y")]),
    ("post_add1", [("applicable", "?r"), ("next", "?r", "?s2"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 1), ("po_pos", "?k"),
                   ("po_rel", "?k", "?R"), ("pox", "?r", "?k", "?x")], [("holds1", "?s2", "?R", "?x")]),
    ("killed2", [("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 2), ("po_neg", "?k"), ("po_rel", "?k", "?R"),
                 ("pox", "?r", "?k", "?x"), ("poy", "?r", "?k", "?y")], [("killed", "?r", "?R", "?x", "?y")]),
    ("killed1", [("applicable", "?r"), ("sv", "?r", "?v"), ("post_atom", "?v", "?k"), ("po_ar", "?k", 1), ("po_neg", "?k"), ("po_rel", "?k", "?R"),
                 ("pox", "?r", "?k", "?x")], [("killed1", "?r", "?R", "?x")]),
]
GA5 = [
    ("frame2", [("applicable", "?r"), ("at", "?r", "?s"), ("next", "?r", "?s2"), ("holds", "?s", "?R", "?x", "?y"), ("not", ("killed", "?r", "?R", "?x", "?y"))],
     [("holds", "?s2", "?R", "?x", "?y")]),
    ("frame1", [("applicable", "?r"), ("at", "?r", "?s"), ("next", "?r", "?s2"), ("holds1", "?s", "?R", "?x"), ("not", ("killed1", "?r", "?R", "?x"))],
     [("holds1", "?s2", "?R", "?x")]),
]
# 群 4A と群 5A の killed・frame: B の frame は st(s, f) の文の個体 f を引き、f が killed でないとき導く。A は (R, x, y) を直接引く。
GROUPS = [("G1A 読み取り・unique_names", GA1), ("G2 pre が破れる", B.G2), ("G3 適用できる", B.G3), ("G4A post の文を導く・取り消す", GA4), ("G5A frame", GA5),
          ("G6 halt の準備", B.G6), ("G7 誤りの報告", B.G7), ("G8 no_confusion の位置の候補", B.G8P + B.G8A + B.G8B),
          ("G9 no_confusion の関係の候補 R", B.G9A + B.G9B + B.G9C + B.G9D), ("G10 halt の候補の束縛", B.G10A + B.G10B)]
