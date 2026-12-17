"""#259 の 4（README 追加 14）: step・pre の破れ・frame を、2 項まで・関係名が定数の形（型検査器の evaluate が読む形）で書く。
形 T: 時点を引数に持つ（st(s, F)）。形 U: 歩みの番号 t ごとに関係を分ける（st_t(F)）。"""

def A(rel, a=None, b=None, neg=False):
    d = {"is": rel}
    if a is not None:
        d["from"] = a
    if b is not None:
        d["to"] = b
    if neg:
        d["neg"] = True
    return d


def law(name, assume, derive):
    return (name, {"kind": "law_rule", "assume": assume, "derive": derive, "require": [], "govern": []})


POS = ("from", "to", "new")
VARS = {"?r", "?k", "?i", "?j", "?x", "?y", "?s", "?s2", "?F", "?R"}


def static_rules():
    rs = []
    for p in POS:
        rs.append(law(f"ix_{p}", [A("i_atom", "?i", "?k"), A("pa_from", "?k", p), A("i_step", "?i", "?r"), A(f"bd_{p}", "?r", "?x")], [A("i_x", "?i", "?x")]))
        rs.append(law(f"iy_{p}", [A("i_atom", "?i", "?k"), A("pa_to", "?k", p), A("i_step", "?i", "?r"), A(f"bd_{p}", "?r", "?y")], [A("i_y", "?i", "?y")]))
        rs.append(law(f"jx_{p}", [A("j_atom", "?j", "?k"), A("po_from", "?k", p), A("j_step", "?j", "?r"), A(f"bd_{p}", "?r", "?x")], [A("j_x", "?j", "?x")]))
        rs.append(law(f"jy_{p}", [A("j_atom", "?j", "?k"), A("po_to", "?k", p), A("j_step", "?j", "?r"), A(f"bd_{p}", "?r", "?y")], [A("j_y", "?j", "?y")]))
    return rs


def step_rules(sfx, st_read, st_write, tmode, tnow=None):
    """1 つの歩みの規則。sfx: 関係名の添字（形 U は _t、形 T は ""）。st_read(F)・st_write(F): 時点の文の原子（形 T は st(s,F)・st(s2,F)、形 U は st_t(F)・st_{t+1}(F)）。"""
    at = [A("at", "?r", "?s")] if tmode else [A("at", "?r", tnow)]
    nxt = [A("next", "?r", "?s2")] if tmode else []
    ih, pf, app, kl = f"ih{sfx}", f"pf{sfx}", f"app{sfx}", f"killed{sfx}"
    rs = []
    for ar, fvr, ffr in ((2, "fv", "ff"), (1, "f1v", "f1f")):
        sent = [A(fvr, "?F", "?R"), A(ffr, "?F", "?x")] + ([A("ft", "?F", "?y")] if ar == 2 else [])
        xy = [A("i_x", "?i", "?x")] + ([A("i_y", "?i", "?y")] if ar == 2 else [])
        rs.append(law(f"ih{ar}{sfx}", [A("i_step", "?i", "?r")] + at + [A("i_atom", "?i", "?k"), A("pa_ar", "?k", ar), A("pa_rel", "?k", "?R")] + xy + sent + [st_read("?s" if tmode else None)],
                      [A(ih, "?i")]))
        jxy = [A("j_x", "?j", "?x")] + ([A("j_y", "?j", "?y")] if ar == 2 else [])
        for kind, pn in (("add", "po_pos"), ("kill", "po_neg")):
            pre = [A("app" + sfx, "?r")] + ([A("next", "?r", "?s2")] if tmode else []) + [A("j_step", "?j", "?r"), A("j_atom", "?j", "?k"), A(pn, "?k"), A("po_ar", "?k", ar), A("po_rel", "?k", "?R")] + jxy + sent
            if kind == "add":
                rs.append(law(f"post_add{ar}{sfx}", pre, [st_write("?s2" if tmode else None)]))
            else:
                rs.append(law(f"kill{ar}{sfx}", pre, [A(kl, "?r", "?F")]))
    rs.append(law(f"pf_pos{sfx}", [A("i_step", "?i", "?r"), A("i_atom", "?i", "?k"), A("pa_pos", "?k"), A(ih, "?i", neg=True)], [A(pf, "?r")]))
    rs.append(law(f"pf_neg{sfx}", [A("i_step", "?i", "?r"), A("i_atom", "?i", "?k"), A("pa_neg", "?k"), A(ih, "?i")], [A(pf, "?r")]))
    rs.append(law(f"app{sfx}", at + [A(pf, "?r", neg=True)], [A(app, "?r")]))
    rs.append(law(f"frame{sfx}", [A(app, "?r")] + at + nxt + [st_read("?s" if tmode else None), A(kl, "?r", "?F", neg=True)], [st_write("?s2" if tmode else None)]))
    return rs


def form_T():
    return static_rules() + step_rules("", lambda s: A("st", s, "?F"), lambda s2: A("st", s2, "?F"), True)


def form_U(n):
    rs = static_rules()
    for t in range(n):
        rs += step_rules(f"_{t}", lambda s, t=t: A(f"st_{t}", "?F"), lambda s2, t=t: A(f"st_{t+1}", "?F"), False, tnow=f"s{t}")
    return rs
