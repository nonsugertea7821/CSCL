"""追加 6 の追記: 衝突の 2 組の外延と頭の比較。使い方: python -I experiments/dictionary_forms/extension_pairs.py（リポジトリの根から）。"""
import os, sys, json
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
r = T.build(); Tt = r[0] if isinstance(r, tuple) else r
rules = T.law_rules(Tt.O); V = T.variables(Tt.O)
F = T.Facts(Tt.syntax_facts()); T.evaluate(rules, F, V)
laws = Tt.O["laws"]
out = {}
for a, b in (("r_verb", "r_isverb"), ("r_kind", "r_ind_kind")):
    A, B = F.by[a], F.by[b]
    out[f"{a}/{b}"] = {"a": len(A), "b": len(B), "共通": len(A & B), "aだけ": len(A - B), "bだけ": len(B - A)}
for a, b in (("kind_is", "ind_kind_self"),):
    out[f"{a}/{b}"] = {x: {"前提": [T.atom(f)[1] for f in laws[x]["assume"]], "頭": [T.atom(f)[1] for f in laws[x]["derive"]]} for x in (a, b)}
heads = {}
for lid, l in laws.items():
    for f in l["derive"]:
        heads.setdefault(T.atom(f)[1], []).append(lid)
out["r_verb を導く法則"] = heads.get("r_verb"); out["r_isverb を導く法則"] = heads.get("r_isverb")
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "extension_pairs.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps(out, ensure_ascii=False, indent=1))
