"""実験N 手順2: 候補A を、型検査器の法則の形で生成する。"""


def A(rel, x, y=None, neg=False):
    f = {"is": rel, "from": x}
    if y is not None:
        f["to"] = y
    if neg:
        f["neg"] = True
    return f


NEQ = lambda x, y: A("same", x, y, neg=True)
VARS = {"X", "Y", "U", "V", "S1", "S2", "K", "P", "A", "B", "L", "U0"}


def rules(K, H):
    R = []
    law = lambda name, assume, derive: R.append((name, {"assume": assume, "derive": [derive], "require": [], "kind": "law_rule"}))
    law("np_probe", [A("probe", "A", "B")], A("np", "A", "B"))
    law("np_sym", [A("np", "A", "B")], A("np", "B", "A"))
    law("np_ref", [A("w", "X", "Y"), A("refto", "X", "A"), A("refto", "Y", "B"), NEQ("A", "B")], A("np", "A", "B"))
    law("topdiff_key", [A("np", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y"), A("key", "X", "K"), A("key", "Y", "K", neg=True)], A("topdiff", "A", "B"))
    law("topdiff_lit", [A("np", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y"), A("kv", "X", "P"), A("plit", "P"), A("pk", "P", "K"),
                        A("key", "Y", "K"), A("kv", "Y", "P", neg=True)], A("topdiff", "A", "B"))
    law("topdiff_sym", [A("topdiff", "B", "A")], A("topdiff", "A", "B"))
    law("cand", [A("np", "A", "B"), A("topdiff", "A", "B", neg=True)], A("cand", "A", "B"))
    law("w_top", [A("np", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y")], A("w", "X", "Y"))
    law("w_dict", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("slot", "X", "S1"), A("skey", "S1", "K"), A("slot", "Y", "S2"),
                   A("skey", "S2", "K"), A("sval", "S1", "U"), A("sval", "S2", "V")], A("w", "U", "V"))
    law("w_lst", [A("w", "X", "Y"), A("lst", "X"), A("lst", "Y"), A("el", "X", "U"), A("el", "Y", "V")], A("w", "U", "V"))
    law("keydiff_l", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("key", "X", "K"), A("key", "Y", "K", neg=True)], A("keydiff", "X", "Y"))
    law("keydiff_r", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("key", "Y", "K"), A("key", "X", "K", neg=True)], A("keydiff", "X", "Y"))
    law("cc_0", [A("cand", "A", "B")], A("cc_0", "A", "B"))
    for j in range(K + 1):
        e = lambda h: f"eq_{j}_{h}"
        law(f"eq{j}_0_refl", [A("hle_0", "X")], A(e(0), "X", "X"))
        law(f"eq{j}_0_ref", [A("w", "X", "Y"), A("refto", "X", "A"), A("refto", "Y", "B"), A(f"cc_{j}", "A", "B")], A(e(0), "X", "Y"))
        law(f"eq{j}_0_dict", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("hle_0", "X"), A("hle_0", "Y")], A(e(0), "X", "Y"))
        law(f"eq{j}_0_lst", [A("w", "X", "Y"), A("lst", "X"), A("lst", "Y"), A("hle_0", "X"), A("hle_0", "Y")], A(e(0), "X", "Y"))
        for h in range(1, H + 1):
            law(f"eq{j}_{h}_up", [A(e(h - 1), "X", "Y")], A(e(h), "X", "Y"))
            law(f"bad{j}_{h}", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("slot", "X", "S1"), A("skey", "S1", "K"), A("slot", "Y", "S2"),
                                A("skey", "S2", "K"), A("sval", "S1", "U"), A("sval", "S2", "V"), A(f"hle_{h - 1}", "U"), A(f"hle_{h - 1}", "V"),
                                A(e(h - 1), "U", "V", neg=True)], A(f"bad_{j}_{h}", "X", "Y"))
            law(f"eq{j}_{h}_dict", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A(f"hle_{h}", "X"), A(f"hle_{h}", "Y"),
                                    A("keydiff", "X", "Y", neg=True), A(f"bad_{j}_{h}", "X", "Y", neg=True)], A(e(h), "X", "Y"))
            law(f"match{j}_{h}_a", [A("w", "X", "Y"), A("el", "Y", "V"), A("el", "X", "U"), A(e(h - 1), "U", "V")], A(f"match_{j}_{h}", "U", "Y"))
            law(f"match{j}_{h}_b", [A("w", "X", "Y"), A("el", "X", "U"), A("el", "Y", "V"), A(e(h - 1), "U", "V")], A(f"match_{j}_{h}", "V", "X"))
            law(f"lbad1_{j}_{h}", [A("w", "X", "Y"), A("lst", "X"), A("lst", "Y"), A("el", "X", "U"), A(f"match_{j}_{h}", "U", "Y", neg=True)], A(f"lbad1_{j}_{h}", "X", "Y"))
            law(f"lbad2_{j}_{h}", [A("w", "X", "Y"), A("lst", "X"), A("lst", "Y"), A("el", "Y", "V"), A("el", "X", "U0"), A(f"match_{j}_{h}", "V", "X", neg=True)], A(f"lbad2_{j}_{h}", "X", "Y"))
            law(f"eq{j}_{h}_lst", [A("w", "X", "Y"), A("lst", "X"), A("lst", "Y"), A("len", "X", "L"), A("len", "Y", "L"), A(f"hle_{h}", "X"), A(f"hle_{h}", "Y"),
                                   A(f"lbad1_{j}_{h}", "X", "Y", neg=True), A(f"lbad2_{j}_{h}", "X", "Y", neg=True)], A(e(h), "X", "Y"))
        law(f"cc_{j + 1}", [A(f"cc_{j}", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y"), A(e(H), "X", "Y")], A(f"cc_{j + 1}", "A", "B"))
    return R
