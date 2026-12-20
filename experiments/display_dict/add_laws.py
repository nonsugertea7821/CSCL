#!/usr/bin/env python3
"""辞書の法則を、基礎の関係・軸・個体にも当てる（ADR 0018 の移行の段 a）。1 回だけ実行する移行の道具。
interp.yaml: 全域（在るものは名づけられる）を exists で、個体の全域（辞書の対象外の種類を除く）、反射（観測で同じ）、語の字面の一意を足す。
ja_dict.yaml・memory.yaml: 辞書の対象外の種類（語、記録）を、int_r_exempt の事実として導く。"""
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
A, V, R = "v_assume", "v_derive", "v_require"
at = lambda is_, f, t=None, **k: {"is": is_, "from": f, **({"to": t} if t is not None else {}), **k}


def edit(path, fn):
    p = ROOT / path
    D = yaml.safe_load(open(p, encoding="utf-8"))
    fn(D)
    yaml.safe_dump(D, open(p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)


def interp(D):
    I, F = D["individuals"], D["facts"]
    for k, d in [("int_r_exempt", "辞書の対象外の種類である"), ("word_text", "語の字面である")]:
        I[k] = {"is": "law_relation", "display": d}
    laws = [("int_obs_refl", "在るものは、観測で自分と同じ"), ("int_obs_refl_ind", "個体は、観測で自分と同じ"),
            ("int_total_ind", "辞書の対象の種類の個体は、名づけられている"), ("int_word_text", "字面が同じ二つの語は、同じ語")]
    for k, d in laws:
        I[k] = {"is": "law_rule", "display": d}
    # 全域: 式を持つ概念（sig_class）から、在るもの（ノード・基礎の関係・軸）に広げる
    for f in F:
        if f.get("from") == "int_total" and f["is"] == A:
            f["to"] = at("exists", "var1")
    add = lambda law, kind, a: F.append({"is": kind, "from": law, "to": a})
    add("int_obs_refl", A, at("exists", "var1")); add("int_obs_refl", V, at("int_r_obs", "var1", "var1"))
    add("int_obs_refl_ind", A, at("is", "var1", "var2")); add("int_obs_refl_ind", V, at("int_r_obs", "var1", "var1"))
    add("int_total_ind", A, at("is", "var1", "var2")); add("int_total_ind", A, at("int_r_exempt", "var2", neg=True)); add("int_total_ind", R, at("int_r_named", "var1"))
    add("int_word_text", A, at("word_text", "var1", "var3")); add("int_word_text", A, at("word_text", "var2", "var3")); add("int_word_text", R, at("same", "var1", "var2"))


def exempt(domain, law, disp, root):
    def fn(D):
        D["individuals"][law + "_self"] = {"is": "law_rule", "display": disp + "（その種類）"}
        D["individuals"][law + "_below"] = {"is": "law_rule", "display": disp + "（下位の種類）"}
        D["facts"] += [{"is": "v_use", "from": domain, "to": "interp"},
                       {"is": A, "from": law + "_self", "to": at("exists", "var1")}, {"is": A, "from": law + "_self", "to": at("same", "var1", root)},
                       {"is": V, "from": law + "_self", "to": at("int_r_exempt", "var1")},
                       {"is": A, "from": law + "_below", "to": at("r_ancestor", "var1", root)},
                       {"is": V, "from": law + "_below", "to": at("int_r_exempt", "var1")}]
    return fn


if __name__ == "__main__":
    import sys
    only = sys.argv[1] if len(sys.argv) > 1 else "all"
    if only in ("all", "interp"):
        edit("cscl/library/interp/interp.yaml", interp)
    if only in ("all", "ja_dict"):
        edit("cscl/library/ja_dict/ja_dict.yaml", exempt("ja_dict", "dict_exempt_word", "語は辞書の対象外", "syntax.word"))
    if only in ("all", "memory"):
        edit("cscl/library/memory/memory.yaml", exempt("memory", "mem_exempt_record", "記録は辞書の対象外", "memory.m_record"))
