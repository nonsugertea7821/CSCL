#!/usr/bin/env python3
"""観測を粗くした世界（≈_k: 式を k 段だけ展開した類が同じ）で、解釈の閉包（L4）が効くかを調べる層を作る。
使い方: python3 experiments/obs_k/build_obsk.py K   （リポジトリの根から。出力: cscl/library/obsk/obsk.yaml）

定義（記号。名前は辞書が付ける）:
  ≈_k(a, b)  : a, b を k 段だけ展開した類が同じ（sig_class_rK）。
  I_k(w, y)  : ν(w, x) ∧ ≈_k(x, y)（命名 ν は interp 層の int_r_named_by）。L4 を ≈_k で閉じたもの。
  拡張 E_k(w, y) : I_k(w, y) のうち、ν(w, y) でないもの（L4 で初めて入る組）。
  同義の組 S_k(v, w) : v ≠ w で、I_k(v, x) と I_k(w, y) が ≈_k(x, y)（Q7 を ≈_k で書いた違反）。
  多義の組 P_k(w, x, y) : I_k(w, x) と I_k(w, y) が ≈_k でない（Q6。≈_k で閉じているので出ない）。
"""
import sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2
A, V, R = "v_assume", "v_derive", "v_require"
at = lambda is_, f, t=None, neg=False: {"is": is_, "from": f, **({"to": t} if t is not None else {}), **({"neg": True} if neg else {})}
ind = {"obsk": {"is": "domain", "display": "粗い観測"}}
f = [{"is": "v_use", "from": "obsk", "to": "syntax"}, {"is": "v_use", "from": "obsk", "to": "interp"}, {"is": "v_presume", "from": "obsk", "to": "closed_world"}]
for k, d in [("ok_r_obs", f"式を {K} 段だけ展開した類が同じ"), ("ok_r_interp", f"語が、{K} 段の観測で同じ概念を指す"), ("ok_r_ext", f"語が、命名の外にある概念を、{K} 段の観測で指す"), ("ok_r_syn", f"二つの語が、{K} 段の観測で同じ概念を指す")]:
    ind[k] = {"is": "law_relation", "display": d}
for k, d in [("ok_obs", "式を k 段だけ展開した類が同じ二つは、粗い観測で同じ"), ("ok_interp_direct", "命名された概念を、語は粗い観測で指す"), ("ok_interp_close", "命名された概念と粗い観測で同じ概念も、語は粗い観測で指す"),
             ("ok_ext", "命名の外にある概念を指す組"), ("ok_syn", "粗い観測で同じ概念を指す、異なる二つの語（Q7 の違反）")]:
    ind[k] = {"is": "law_rule", "display": d}
add = lambda l, kind, a: f.append({"is": kind, "from": l, "to": a})
add("ok_obs", A, at(f"sig_class_r{K}", "var1", "var3")); add("ok_obs", A, at(f"sig_class_r{K}", "var2", "var3")); add("ok_obs", V, at("ok_r_obs", "var1", "var2"))
add("ok_interp_direct", A, at("int_r_named_by", "var1", "var2")); add("ok_interp_direct", V, at("ok_r_interp", "var1", "var2"))
add("ok_interp_close", A, at("int_r_named_by", "var1", "var2")); add("ok_interp_close", A, at("ok_r_obs", "var2", "var3")); add("ok_interp_close", V, at("ok_r_interp", "var1", "var3"))
add("ok_ext", A, at("ok_r_interp", "var1", "var2")); add("ok_ext", A, at("int_r_named_by", "var1", "var2", neg=True)); add("ok_ext", V, at("ok_r_ext", "var1", "var2"))
add("ok_syn", A, at("ok_r_interp", "var1", "var3")); add("ok_syn", A, at("ok_r_interp", "var2", "var4")); add("ok_syn", A, at("ok_r_obs", "var3", "var4")); add("ok_syn", A, at("same", "var1", "var2", neg=True)); add("ok_syn", V, at("ok_r_syn", "var1", "var2"))
yaml.safe_dump({"domain": "obsk", "individuals": ind, "facts": f}, open(ROOT / "cscl/library/obsk/obsk.yaml", "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
c = yaml.safe_load(open(ROOT / "cscl.yaml"))
if "cscl/library/obsk/*.yaml" not in c["library"]: c["library"].append("cscl/library/obsk/*.yaml")
yaml.safe_dump(c, open(ROOT / "cscl.yaml", "w"), allow_unicode=True, sort_keys=False)
print("K =", K)
