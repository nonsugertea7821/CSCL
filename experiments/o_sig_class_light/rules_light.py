"""実験O 手順2: 軽くした規則を、型検査器の法則の形で生成する（変更: 段の絞り込み、K=4、高さごとのコピーの除去）。"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "n_sig_class_in_checker"))
from rules_cscl import A, NEQ, VARS  # noqa: E402,F401


def rules(K, H):
    R = []
    law = lambda name, assume, derive: R.append((name, {"assume": assume, "derive": [derive], "require": [], "kind": "law_rule"}))
    # 段に依らない部分（実験N と同じ）
    law("np_probe", [A("probe", "A", "B")], A("np", "A", "B"))
    law("np_sym", [A("np", "A", "B")], A("np", "B", "A"))
    law("np_ref", [A("w", "X", "Y"), A("refto", "X", "A"), A("refto", "Y", "B"), NEQ("A", "B")], A("np", "A", "B"))
    law("topdiff_key", [A("np", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y"), A("key", "X", "K"), A("key", "Y", "K", neg=True)], A("topdiff", "A", "B"))
    law("topdiff_lit", [A("np", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y"), A("kv", "X", "P"), A("plit", "P"), A("pk", "P", "K"),
                        A("key", "Y", "K"), A("kv", "Y", "P", neg=True)], A("topdiff", "A", "B"))
    law("topdiff_sym", [A("topdiff", "B", "A")], A("topdiff", "A", "B"))
    law("cand", [A("np", "A", "B"), A("topdiff", "A", "B", neg=True)], A("cand", "A", "B"))
    law("keydiff_l", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("key", "X", "K"), A("key", "Y", "K", neg=True)], A("keydiff", "X", "Y"))
    law("keydiff_r", [A("w", "X", "Y"), A("dict", "X"), A("dict", "Y"), A("key", "Y", "K"), A("key", "X", "K", neg=True)], A("keydiff", "X", "Y"))
    law("cc_0", [A("cand", "A", "B")], A("cc_0", "A", "B"))
    for j in range(K):
        w = "w" if j == 0 else f"w_{j}"
        if j == 0:
            law("w_top", [A("np", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y")], A("w", "X", "Y"))
        else:
            law(f"w{j}_top", [A(f"cc_{j}", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y")], A(w, "X", "Y"))
        law(f"w{j}_dict", [A(w, "X", "Y"), A("dict", "X"), A("dict", "Y"), A("slot", "X", "S1"), A("skey", "S1", "K"), A("slot", "Y", "S2"),
                           A("skey", "S2", "K"), A("sval", "S1", "U"), A("sval", "S2", "V")], A(w, "U", "V"))
        law(f"w{j}_lst", [A(w, "X", "Y"), A("lst", "X"), A("lst", "Y"), A("el", "X", "U"), A("el", "Y", "V")], A(w, "U", "V"))
        e = lambda h: f"eq_{j}_{h}"
        lt = lambda h: f"eqlt_{j}_{h}"      # 高さが h 未満の対の等しさ
        law(f"eq{j}_0_refl", [A("hx_0", "X")], A(e(0), "X", "X"))
        law(f"eq{j}_0_ref", [A(w, "X", "Y"), A("refto", "X", "A"), A("refto", "Y", "B"), A(f"cc_{j}", "A", "B")], A(e(0), "X", "Y"))
        law(f"eq{j}_0_dict", [A(w, "X", "Y"), A("dict", "X"), A("dict", "Y"), A("hx_0", "X"), A("hx_0", "Y")], A(e(0), "X", "Y"))
        law(f"eq{j}_0_lst", [A(w, "X", "Y"), A("lst", "X"), A("lst", "Y"), A("hx_0", "X"), A("hx_0", "Y")], A(e(0), "X", "Y"))
        law(f"lt{j}_1", [A(e(0), "X", "Y")], A(lt(1), "X", "Y"))
        for h in range(1, H + 1):
            law(f"bad{j}_{h}", [A(w, "X", "Y"), A("dict", "X"), A("dict", "Y"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"),
                                A("slot", "X", "S1"), A("skey", "S1", "K"), A("slot", "Y", "S2"), A("skey", "S2", "K"),
                                A("sval", "S1", "U"), A("sval", "S2", "V"), A(lt(h), "U", "V", neg=True)], A(f"bad_{j}_{h}", "X", "Y"))
            law(f"eq{j}_{h}_dict", [A(w, "X", "Y"), A("dict", "X"), A("dict", "Y"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"),
                                    A("keydiff", "X", "Y", neg=True), A(f"bad_{j}_{h}", "X", "Y", neg=True)], A(e(h), "X", "Y"))
            law(f"match{j}_{h}_a", [A(w, "X", "Y"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"), A("el", "Y", "V"), A("el", "X", "U"), A(lt(h), "U", "V")], A(f"match_{j}_{h}", "U", "Y"))
            law(f"match{j}_{h}_b", [A(w, "X", "Y"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"), A("el", "X", "U"), A("el", "Y", "V"), A(lt(h), "U", "V")], A(f"match_{j}_{h}", "V", "X"))
            law(f"lbad1_{j}_{h}", [A(w, "X", "Y"), A("lst", "X"), A("lst", "Y"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"), A("el", "X", "U"),
                                   A(f"match_{j}_{h}", "U", "Y", neg=True)], A(f"lbad1_{j}_{h}", "X", "Y"))
            law(f"lbad2_{j}_{h}", [A(w, "X", "Y"), A("lst", "X"), A("lst", "Y"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"), A("el", "Y", "V"),
                                   A(f"match_{j}_{h}", "V", "X", neg=True)], A(f"lbad2_{j}_{h}", "X", "Y"))
            law(f"eq{j}_{h}_lst", [A(w, "X", "Y"), A("lst", "X"), A("lst", "Y"), A("len", "X", "L"), A("len", "Y", "L"), A(f"hx_{h}", "X"), A(f"hx_{h}", "Y"),
                                   A(f"lbad1_{j}_{h}", "X", "Y", neg=True), A(f"lbad2_{j}_{h}", "X", "Y", neg=True)], A(e(h), "X", "Y"))
            law(f"lt{j}_{h + 1}_a", [A(e(h), "X", "Y")], A(lt(h + 1), "X", "Y"))
            law(f"lt{j}_{h + 1}_b", [A(lt(h), "X", "Y")], A(lt(h + 1), "X", "Y"))
        law(f"cc_{j + 1}", [A(f"cc_{j}", "A", "B"), A("obj", "A", "X"), A("obj", "B", "Y"), A(lt(H + 1), "X", "Y")], A(f"cc_{j + 1}", "A", "B"))
    return R
