#!/usr/bin/env python3
"""解釈を CSCL の法則として定義し、辞書（語の個体と、語から概念への文）を作る。
使い方: python3 experiments/interpretation/build.py   （リポジトリの根から）
出力: cscl/library/interp/interp.yaml（定義: 関係 3 つと法則 5 本）、cscl/library/ja_dict/ja_dict.yaml（辞書: ノードの表示語から作る）

解釈の定義（記号。名前は辞書が付ける）:
  観測 ≈      : 概念 x, y が、式を最後まで展開して同じ類に入ること（sig_class）。同値関係。
  命名 ν      : 語 w から概念 x への文 {is: v_refer, from: w, to: x}（辞書の項目）。
  解釈 I      : 命名 ν を、観測 ≈ の下で閉じたもの。I(w, y) ⇔ ∃x. ν(w, x) ∧ x ≈ y。
  名づけられた : N(y) ⇔ ∃w. I(w, y)。
解釈が一意である条件（要請の 3 本）:
  多義なし : I(w, x) ∧ I(w, y) → x ≈ y
  同義なし : I(w, x) ∧ I(v, y) ∧ x ≈ y → w = v
  全域     : 概念 y（式を持つもの）は、名づけられている
"""
import sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
import type_checker as TC

A, V, R = "v_assume", "v_derive", "v_require"
at = lambda is_, f, t=None: {"is": is_, "from": f, **({"to": t} if t is not None else {})}


def interp():
    ind = {"interp": {"is": "domain", "display": "解釈"}}
    for k, d in [("int_r_obs", "観測で同じ概念である"), ("int_r_named_by", "語が概念を命名している"), ("int_r_interp", "語が解釈で概念を指す"), ("int_r_named", "解釈で名づけられた概念である")]:
        ind[k] = {"is": "law_relation", "display": d}
    laws = [("int_obs", "式を最後まで展開した類が同じ二つは、観測で同じ"),
            ("int_named_by", "辞書の文は、語が概念を命名していること"),
            ("int_interp_direct", "命名された概念を、語は解釈で指す"),
            ("int_interp_close", "命名された概念と観測で同じ概念も、語は解釈で指す"),
            ("int_named", "語が解釈で指す概念は、名づけられている"),
            ("int_no_polysemy", "語が解釈で指す二つの概念は、観測で同じ"),
            ("int_no_synonym", "観測で同じ概念を解釈で指す二つの語は、同じ語"),
            ("int_total", "式を持つ概念は、名づけられている")]
    for k, d in laws:
        ind[k] = {"is": "law_rule", "display": d}
    f = [{"is": "v_use", "from": "interp", "to": "syntax"}]
    add = lambda law, kind, a: f.append({"is": kind, "from": law, "to": a})
    add("int_obs", A, at("sig_class", "var1", "var3")); add("int_obs", A, at("sig_class", "var2", "var3")); add("int_obs", V, at("int_r_obs", "var1", "var2"))
    for a in (at("fact_verb", "var3", "syntax.v_refer"), at("fact_from", "var3", "var1"), at("fact_to", "var3", "var2"), at("is", "var1", "word")):
        add("int_named_by", A, a)
    add("int_named_by", V, at("int_r_named_by", "var1", "var2"))
    add("int_interp_direct", A, at("int_r_named_by", "var1", "var2")); add("int_interp_direct", V, at("int_r_interp", "var1", "var2"))
    add("int_interp_close", A, at("int_r_named_by", "var1", "var2")); add("int_interp_close", A, at("int_r_obs", "var2", "var3")); add("int_interp_close", V, at("int_r_interp", "var1", "var3"))
    add("int_named", A, at("int_r_interp", "var1", "var2")); add("int_named", V, at("int_r_named", "var2"))
    add("int_no_polysemy", A, at("int_r_interp", "var1", "var2")); add("int_no_polysemy", A, at("int_r_interp", "var1", "var3")); add("int_no_polysemy", R, at("int_r_obs", "var2", "var3"))
    add("int_no_synonym", A, at("int_r_interp", "var1", "var2")); add("int_no_synonym", A, at("int_r_interp", "var3", "var4")); add("int_no_synonym", A, at("int_r_obs", "var2", "var4")); add("int_no_synonym", R, at("same", "var1", "var3"))
    add("int_total", A, at("sig_class", "var1", "var2")); add("int_total", R, at("int_r_named", "var1"))
    return {"domain": "interp", "individuals": ind, "facts": f}


def dictionary():
    T, O, Dm = TC.build()
    words, inds, facts = {}, {"ja_dict": {"is": "domain", "display": "日本語の辞書"}}, [{"is": "v_use", "from": "ja_dict", "to": d} for d in ("syntax", "ontology", "std", "runtime", "ja_basic", "en_basic")]
    for nid, n in T.N.items():
        d = n.get("display")
        if not d:
            continue
        w = words.setdefault(d, f"w{len(words)}")
        inds[w] = {"is": "word", "val": {"text": d}}
        facts.append({"is": "v_refer", "from": w, "to": nid})
    return {"domain": "ja_dict", "individuals": inds, "facts": facts}, len(T.N), len(words)


if __name__ == "__main__":
    dump = lambda d, p: yaml.safe_dump(d, open(ROOT / p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    # 辞書は、辞書の領域を足す前の世界（ノード）から作る。先に、既存の辞書と定義を外した状態で読む
    cfg = yaml.safe_load(open(ROOT / "cscl.yaml"))
    cfg["library"] = [x for x in cfg["library"] if "interp" not in x and "ja_dict" not in x]
    yaml.safe_dump(cfg, open(ROOT / "cscl.yaml", "w"), allow_unicode=True, sort_keys=False)
    d, n, nw = dictionary()
    dump(d, "cscl/library/ja_dict/ja_dict.yaml"); dump(interp(), "cscl/library/interp/interp.yaml")
    cfg["library"] += ["cscl/library/ja_dict/*.yaml", "cscl/library/interp/*.yaml"]
    yaml.safe_dump(cfg, open(ROOT / "cscl.yaml", "w"), allow_unicode=True, sort_keys=False)
    print(f"ノード {n}、語 {nw}、辞書の文 {len(d['facts']) - 6}")
