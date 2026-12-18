"""追加 4: 辞書の領域に一意辞書の法則（W・C・Wd）を置く・置かないで、検査の結果を見る。使い方: python -I dict_forms_d2_unique.py（リポジトリの根から）。"""
import os, sys, json, tempfile
import yaml
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dict_forms as D, dict_forms_d2 as X

HERE = os.path.dirname(os.path.abspath(__file__))
docs = D.load_lib(); P = "cscl/library/ja_dict/ja_dict.yaml"


def base_laws(d):
    """追加 3 の 5 回目の法則（r_known の導出 3 本と dict_target_concept）。"""
    I, F = d["individuals"], d["facts"]
    I["r_known"] = {"is": "law_relation", "display": "領域にある"}
    for lid, disp, prem in (("known_by_domain", "領域にあるものは、領域にある", {"is": "domain", "from": "var1", "to": "var2"}),
                            ("known_by_exists", "在るものは、領域にある", {"is": "exists", "from": "var1"}),
                            ("known_by_law_domain", "領域にある法則は、領域にある", {"is": "law_domain", "from": "var1", "to": "var2"})):
        I[lid] = {"is": "law_rule", "display": disp}
        F += [{"is": "v_assume", "from": lid, "to": prem}, {"is": "v_derive", "from": lid, "to": {"is": "r_known", "from": "var1"}}]
    I["dict_target_concept"] = {"is": "law_rule", "display": "辞書の語が指す相手は概念"}
    for a in ({"is": "fact_verb", "from": "var1", "to": "v_refer"}, {"is": "fact_from", "from": "var1", "to": "var2"}, {"is": "fact_to", "from": "var1", "to": "var3"}):
        F.append({"is": "v_assume", "from": "dict_target_concept", "to": a})
    F.append({"is": "v_require", "from": "dict_target_concept", "to": {"is": "r_known", "from": "var3"}})


def pair(lid, d, key_pos, val_pos, extra=()):
    """key_pos が同じで val_pos が異なる 2 つの文は、val が同じ、を求める法則。key_pos・val_pos は fact_from / fact_to。"""
    d["individuals"][lid] = {"is": "law_rule", "display": lid}
    A = lambda a: d["facts"].append({"is": "v_assume", "from": lid, "to": a})
    for i, (k, v) in ((1, ("var2", "var3")), (2, ("var2", "var4"))):
        pass
    A({"is": "fact_verb", "from": "var1", "to": "v_refer"}); A({"is": "fact_verb", "from": "var5", "to": "v_refer"})
    # key は var2（両方の文で同じ）、val は var3 と var4
    kk, vv = ("fact_from", "fact_to") if key_pos == "from" else ("fact_to", "fact_from")
    A({"is": kk, "from": "var1", "to": "var2"}); A({"is": kk, "from": "var5", "to": "var2"})
    A({"is": vv, "from": "var1", "to": "var3"}); A({"is": vv, "from": "var5", "to": "var4"})
    for e in extra: A(e)
    d["facts"].append({"is": "v_require", "from": lid, "to": {"is": "same", "from": "var3", "to": "var4"}})


# 最初の実行の結果: Wd は範囲 b・共有型でも成功した（法則の個体 r_verb などには domain の文がなく、law_domain がある。Wd の前提に当たらない）。結果は results/d2_unique_first/ に残す。
# 追加の実行: Wl（Wd の domain を law_domain に変える）を足して、同じ組み合わせで実行する。
# 2 回目の結果: Wl も範囲 b・共有型で成功した。変数 var6 は structure 領域でだけ定義され（既定の設定では読まれない）、未定義の名は定数として扱われて、法則が当たらなかったと分かった（検査器は誤りとして報告しない）。results/d2_unique_second/ に残す。
# 3 回目: Wd・Wl の領域の変数を、signature で定義された変数 self にする。
LAWS = {
    "none": lambda d: None,
    "W": lambda d: pair("dict_word_one_concept", d, "from", "to"),
    "C": lambda d: pair("dict_concept_one_word", d, "to", "from"),
    "Wd": lambda d: pair("dict_word_one_concept_in_domain", d, "from", "to", [{"is": "domain", "from": "var3", "to": "self"}, {"is": "domain", "from": "var4", "to": "self"}]),
    "Wl": lambda d: pair("dict_word_one_concept_in_law_domain", d, "from", "to", [{"is": "law_domain", "from": "var3", "to": "self"}, {"is": "law_domain", "from": "var4", "to": "self"}]),
    "W+C": lambda d: (pair("dict_word_one_concept", d, "from", "to"), pair("dict_concept_one_word", d, "to", "from")),
}


def attempt(stage, mode, law, synonym=False):
    with tempfile.TemporaryDirectory() as dst:
        X.build(dst, docs, stage, mode, "v_refer", "bare")
        d = yaml.safe_load(open(os.path.join(dst, P), encoding="utf-8"))
        base_laws(d)
        if synonym:
            d["individuals"]["w_en_go"] = {"is": "word", "val": {"text": "move"}}
            d["facts"].append({"is": "v_refer", "from": "w_en_go", "to": "j_go" if False else "ja_basic.j_go"})
        LAWS[law](d)
        yaml.safe_dump(d, open(os.path.join(dst, P), "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
        code, lines, _ = X.run(dst)
        return {"code": code, "lines": len(lines), "head": lines[:5]}


res = {}
for law in ("Wd", "Wl"):
    for stage in ("a", "b"):
        for mode in ("share", "separate"):
            k = f"{law}|{stage}-{mode}"; res[k] = attempt(stage, mode, law); print(k, res[k]["code"], res[k]["lines"], res[k]["head"][:3], flush=True)
for law in ():
    k = f"{law}|a-share|synonym(move)"; res[k] = attempt("a", "share", law, True); print(k, res[k]["code"], res[k]["lines"], res[k]["head"][:3], flush=True)
json.dump(res, open(os.path.join(HERE, "results", "d2_unique.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
