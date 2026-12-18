"""追加 3: 辞書の領域に法則を足して、誤った項目が検査の失敗に変わるか。使い方: python -I dict_forms_d2_law.py（リポジトリの根から）。"""
import os, sys, json, tempfile
import yaml
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dict_forms as D, dict_forms_d2 as X

HERE = os.path.dirname(os.path.abspath(__file__))
docs = D.load_lib(); P = "cscl/library/ja_dict/ja_dict.yaml"
res = {}


# 最初の実行（求める文 r_concept）は results/d2_law_first/ に残す。r_concept は「動詞でないノード」を導く関係で、検査が通るはずの辞書でも 110 件（範囲 a）が反した。
# 求める文に、ノードと個体のどちらにも成り立つ domain(c, d)（c はどこかの領域にある）を足して再実行する。
# また、誤った項目は、最初は語の個体 w0 を使ったが、別々の作り方では w0 がなく別の理由で失敗したため、存在する語の個体の先頭を使う。
# 2 回目（求める文 domain(c, d)）は、検査器が「require に、肯定の前提に出てこない変数がある」と返した（求める文の変数 d が前提にない）。結果は results/d2_law_second/ に残す。
# 3 回目: 導出の法則 known_by_domain（domain(x, d) ならば r_known(x)）と、求める文 r_known(c)。
# 3 回目の結果: 範囲 a は、検査が通るはずの辞書で 1 件（signature.any）、誤った項目を足すと 2 件。範囲 b は 311 件（個体のすべて）。結果は results/d2_law_third/ に残す。
# 4 回目の結果: 3 回目と同じ件数（範囲 a で 1 件、範囲 b で 311 件）。検査器の世界では、個体と根のノード any は領域の接頭辞を持たず、他のノードは 領域.識別子。結果は results/d2_law_fourth/ に残す。
# 5 回目: 概念の参照を、個体と signature のノードは識別子だけ、他のノードは 領域.識別子にする（build の ref_style="bare"）。
# 4 回目: r_known を導く規則を 3 本にする（exists(x)＝ノード、domain(x, d)＝個体、law_domain(x, d)＝法則の個体）。
REQS = ["r_concept", "domain", "r_known", "r_known3"]


def law(d, verb_name, with_word_kind, req="r_concept"):
    d["individuals"]["dict_target_concept"] = {"is": "law_rule", "display": "辞書の語が指す相手は概念"}
    if req in ("r_known", "r_known3"):
        d["individuals"]["r_known"] = {"is": "law_relation", "display": "領域にある"}
        d["individuals"]["known_by_domain"] = {"is": "law_rule", "display": "領域にあるものは、領域にある"}
        d["facts"] += [{"is": "v_assume", "from": "known_by_domain", "to": {"is": "domain", "from": "var1", "to": "var2"}},
                       {"is": "v_derive", "from": "known_by_domain", "to": {"is": "r_known", "from": "var1"}}]
        if req == "r_known3":
            d["individuals"]["known_by_exists"] = {"is": "law_rule", "display": "在るものは、領域にある"}
            d["individuals"]["known_by_law_domain"] = {"is": "law_rule", "display": "領域にある法則は、領域にある"}
            d["facts"] += [{"is": "v_assume", "from": "known_by_exists", "to": {"is": "exists", "from": "var1"}},
                           {"is": "v_derive", "from": "known_by_exists", "to": {"is": "r_known", "from": "var1"}},
                           {"is": "v_assume", "from": "known_by_law_domain", "to": {"is": "law_domain", "from": "var1", "to": "var2"}},
                           {"is": "v_derive", "from": "known_by_law_domain", "to": {"is": "r_known", "from": "var1"}}]
    f = d["facts"]
    A = lambda a: f.append({"is": "v_assume", "from": "dict_target_concept", "to": a})
    A({"is": "fact_verb", "from": "var1", "to": verb_name})
    A({"is": "fact_from", "from": "var1", "to": "var2"})
    if with_word_kind: A({"is": "is", "from": "var2", "to": "word"})
    A({"is": "fact_to", "from": "var1", "to": "var3"})
    f.append({"is": "v_require", "from": "dict_target_concept", "to": ({"is": "r_concept", "from": "var3"} if req == "r_concept" else {"is": "domain", "from": "var3", "to": "var4"} if req == "domain" else {"is": "r_known", "from": "var3"})})


def attempt(stage, mode, verb_name, with_word_kind, bad, req):
    with tempfile.TemporaryDirectory() as dst:
        X.build(dst, docs, stage, mode, "v_refer", "bare")
        d = yaml.safe_load(open(os.path.join(dst, P), encoding="utf-8"))
        law(d, verb_name, with_word_kind, req)
        if bad:
            w = next(k for k, v in d["individuals"].items() if "val" in v)
            d["facts"].append({"is": "v_refer", "from": w, "to": "std.no_such_node"})
        yaml.safe_dump(d, open(os.path.join(dst, P), "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
        code, lines, _ = X.run(dst)
        return {"code": code, "lines": len(lines), "head": lines[:3]}


for req in REQS[3:]:   # 5 回目も r_known3
  for verb_name in ("v_refer", "syntax.v_refer"):
    for wk in (True, False):
        for stage in ("a", "b"):
            for mode in ("share", "separate"):
                for bad in (False, True):
                    k = f"{req}|{verb_name}|word={wk}|{stage}-{mode}|bad={bad}"
                    res[k] = attempt(stage, mode, verb_name, wk, bad, req)
                    print(k, res[k]["code"], res[k]["lines"], res[k]["head"][:2], flush=True)
json.dump(res, open(os.path.join(HERE, "results", "d2_law.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
