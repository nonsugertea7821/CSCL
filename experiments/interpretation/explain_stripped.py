#!/usr/bin/env python3
"""interp.yaml の定義を、表示語を使わず、記号と基礎の関係だけで書き出す。名前は、合意のあとに辞書で付ける。
記号: ≈ 観測 / ν 命名 / I 解釈 / N 名づけられた / κ(x) 式を最後まで展開した類 / W 語の集合 / ρ₀ 「述べる」動詞 / τ 文（動詞・始点・終点）"""
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
D = yaml.safe_load(open(ROOT / "cscl/library/interp/interp.yaml", encoding="utf-8"))
VAR = {"var1": "a", "var2": "b", "var3": "c", "var4": "d"}
REL = {"int_r_obs": "≈", "int_r_named_by": "ν", "int_r_interp": "I", "int_r_named": "N"}
v = lambda x: VAR.get(x, x)


def atom(a):
    r, f, t = a["is"], v(a["from"]), (v(a["to"]) if "to" in a else None)
    if r in REL: return f"{REL[r]}({f})" if t is None else f"{REL[r]}({f}, {t})"
    if r == "sig_class": return f"κ({f}) = κ-class {t}" if False else f"κ({f}) = {t}"
    if r == "same": return f"{f} = {t}"
    if r == "is": return f"{f} ∈ W"
    if r == "fact_verb": return f"verb({f}) = ρ₀"
    if r == "fact_from": return f"from({f}) = {t}"
    if r == "fact_to": return f"to({f}) = {t}"
    return f"{r}({f}, {t})"


laws = {}
for f in D["facts"]:
    if f["is"] in ("v_assume", "v_derive", "v_require"):
        laws.setdefault(f["from"], {"A": [], "V": [], "R": []})[{"v_assume": "A", "v_derive": "V", "v_require": "R"}[f["is"]]].append(atom(f["to"]))
print("記号: ≈ 観測 / ν 命名 / I 解釈 / N 名づけられた / κ(x) = x の式を最後まで展開した類 / W = 語（val.text を持つ個体）の集合 / ρ₀ = 述べる動詞 / 文 t は (verb, from, to) を持つ")
print("\n【定義】導く法則（前提 ⇒ 結論）")
for k, l in laws.items():
    if l["V"]: print(f"  L{list(laws).index(k)+1}: " + " ∧ ".join(l["A"]) + " ⇒ " + l["V"][0])
print("\n【要請】成り立つことを求める法則（前提 ⇒ 要請）")
for k, l in laws.items():
    if l["R"]: print(f"  Q{list(laws).index(k)+1}: " + " ∧ ".join(l["A"]) + " ⇒ " + l["R"][0])
