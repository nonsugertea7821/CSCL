#!/usr/bin/env python3
"""exec.yaml の定義を、表示語を使わず、記号と基礎の関係だけで書き出す。"""
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
D = yaml.safe_load(open(ROOT / "cscl/library/exec/exec.yaml", encoding="utf-8"))
VAR = {"var1": "a", "var2": "b", "var3": "c", "var4": "d", "var5": "e"}
REL = {"x_r_before": "Bf", "x_r_after": "Af", "x_r_by": "By", "x_r_pre": "Pr", "x_r_pos": "Ad", "x_r_neg": "Rm", "x_r_in": "In", "x_r_want": "Wn", "x_r_holds": "H", "x_r_has_next": "Nx", "x_r_halted": "Ht"}
v = lambda x: VAR.get(x, x)


def atom(a):
    r, f, t = a["is"], v(a["from"]), (v(a["to"]) if "to" in a else None)
    neg = "¬" if a.get("neg") else ""
    if r in REL: return neg + (f"{REL[r]}({f})" if t is None else f"{REL[r]}({f}, {t})")
    if r == "same": return f"{f} = {t}"
    if r == "r_ind_kind": return f"{f} ∈ State"
    if r in ("fact_verb", "fact_from", "fact_to"): return None
    return f"{r}({f}, {t})"


laws = {}
for f in D["facts"]:
    if f["is"] in ("v_assume", "v_derive", "v_require"):
        laws.setdefault(f["from"], {"A": [], "V": [], "R": []})[{"v_assume": "A", "v_derive": "V", "v_require": "R"}[f["is"]]].append(atom(f["to"]))
print("記号: Bf(t, σ) 歩み t の前の状態 σ / Af(t, σ′) 後の状態 / By(t, o) 使う書き換え規則 o / Pr(o, φ) 前提の文 / Ad(o, φ) 加える文 / Rm(o, φ) 取り除く文 / In(σ, φ) 状態に含まれる文 / Wn(σ, φ) 成り立つべき文")
print("      H(σ, φ) 状態 σ で文 φ が成り立つ / Nx(σ) 状態 σ から出る歩みがある / Ht(σ) 止まった状態 / State 状態の集合")
print("\n【基礎の関係を 2 項の関係に直す】R ∈ {Bf, Af, By, Pr, Ad, Rm, In, Wn} の各々: verb(c) = ρ_R ∧ from(c) = a ∧ to(c) = b ⇒ R(a, b)")
print("\n【導く法則（前提 ⇒ 結論）】")
for k, l in laws.items():
    if l["V"] and not k.startswith("x_base"): print(f"  {k}: " + " ∧ ".join(x for x in l["A"] if x) + " ⇒ " + l["V"][0])
print("\n【要請（前提 ⇒ 要請）】")
for k, l in laws.items():
    if l["R"]: print(f"  {k}: " + " ∧ ".join(x for x in l["A"] if x) + " ⇒ " + l["R"][0])
