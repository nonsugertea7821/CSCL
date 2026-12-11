"""構造の類（sig_class）を導く規則を、ライブラリのファイル cscl/library/structure/structure.yaml に書き出す（ADR 0009）。
使い方: python cscl/bootstrap/sig_class/gen_sig_class.py [K=4] [H=5]
K は細分の回数、H は式の高さの最大。データが深くなれば、この値を上げて、再生成する。
規則の形は、実験 O（exp/o-sig-class-light）の rules_light.py と同じ。関係の名前は sc_ を前置きする。
符号化（式の部分を関係の文にする）は、型検査器の structure_facts が行う。"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
K = int(sys.argv[1]) if len(sys.argv) > 1 else 4
H = int(sys.argv[2]) if len(sys.argv) > 2 else 5
VAR = {n: f"var{i + 1}" for i, n in enumerate(["X", "Y", "U", "V", "S1", "S2", "K", "P", "A", "B", "L"])}
EDB = {"node": "ノード", "obj": "ノードの式の本体", "dict": "辞書", "lst": "リスト", "lit": "リテラル", "refto": "他のノードへの参照",
       "key": "辞書の鍵", "slot": "辞書の鍵と値の対の入れ物", "skey": "入れ物の鍵", "sval": "入れ物の値", "kv": "辞書が持つ（鍵、リテラルの値）の組",
       "pk": "組の鍵", "plit": "値がリテラルの組", "el": "リストの要素", "len": "リストの長さ"}
EDB |= {f"hx_{h}": f"高さがちょうど{h}" for h in range(H + 1)}
rels, laws, facts = {}, {}, []


def A(rel, x, y=None, neg=False):
    f = {"is": rel if rel == "same" else "sc_" + rel, "from": VAR[x]}
    if y is not None:
        f["to"] = VAR[y]
    if neg:
        f["neg"] = True
    return f


def law(name, assume, derive):
    laws["scl_" + name] = len(laws)
    for a in assume:
        facts.append({"is": "v_assume", "from": "scl_" + name, "to": a})
    d = dict(derive)
    facts.append({"is": "v_derive", "from": "scl_" + name, "to": d})
    rels.setdefault(d["is"], f"構造の類の計算: {d['is'][3:]}")


NEQ = lambda x, y: {"is": "same", "from": VAR[x], "to": VAR[y], "neg": True}
law("np_all", [A("node", "A"), A("node", "B"), NEQ("A", "B")], A("np", "A", "B"))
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
    lt = lambda h: f"eqlt_{j}_{h}"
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
# 構造の類で同じ2つは、同じ名前で書く（法則 one_structure と同じ内容を、規則で導いた類 cc_K で読む）
laws["scl_one_structure_by_rules"] = len(laws)
facts.append({"is": "v_assume", "from": "scl_one_structure_by_rules", "to": A(f"cc_{K}", "A", "B")})
facts.append({"is": "v_require", "from": "scl_one_structure_by_rules", "to": {"is": "same", "from": VAR["A"], "to": VAR["B"]}})
out = ["domain: structure", "",
       "# 生成物: python cscl/bootstrap/sig_class/gen_sig_class.py（手で編集しない）", f"# K={K}, H={H}", "",
       "individuals:", "  structure: {is: domain, display: 構造の類の計算}"]
for i in range(6, 12):
    out.append(f"  var{i}: {{is: variable, display: 変数{i}}}")
for n, d in EDB.items():
    out.append(f"  sc_{n}: {{is: law_relation, display: '構造の類の計算の入力: {d}'}}")
for n, d in sorted(rels.items()):
    out.append(f"  {n}: {{is: law_relation, display: '{d}'}}")
for n in laws:
    out.append(f"  {n}: {{is: law_rule, display: '構造の類の計算の規則: {n[4:]}'}}")
out += ["", "facts:", "  - {is: v_use, from: structure, to: syntax}", "  - {is: v_presume, from: structure, to: closed_world}"]
import json
for f in facts:
    out.append("  - " + json.dumps(f, ensure_ascii=False))
(ROOT / "cscl/library/structure").mkdir(parents=True, exist_ok=True)
(ROOT / "cscl/library/structure/structure.yaml").write_text("\n".join(out) + "\n", encoding="utf-8")
print(f"規則 {len(laws)}、関係 {len(rels) + len(EDB)}、文 {len(facts)}")
