"""追加 6: 書く領域から見える概念で、衝突 5 語がどう絞れるか。使い方: python -I experiments/dictionary_forms/visible_context.py（リポジトリの根から）。"""
import os, sys, json
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T

r = T.build(); Tt = r[0] if isinstance(r, tuple) else r
rules = T.law_rules(Tt.O); V = T.variables(Tt.O)
F = T.Facts(Tt.syntax_facts()); T.evaluate(rules, F, V)
vis = {}
for a, b in F.by["r_visible"]:
    vis.setdefault(a, set()).add(b)
res = {"r_visible_pairs": sum(len(v) for v in vis.values()), "visible": {k: sorted(v) for k, v in sorted(vis.items())}}
words = {
    "依存する": [("ontology", "v_depend"), ("ontology", "depend")],
    "同じである": [("ontology", "same"), ("signature", "same")],
    "上位である": [("ontology", "above"), ("syntax", "r_parent")],
    "動詞である": [("syntax", "r_verb"), ("syntax", "r_isverb")],
    "個体の種類": [("syntax", "kind_is"), ("syntax", "ind_kind_self")],
}
doms = ["signature", "ontology", "syntax", "std", "runtime", "ja_basic", "en_basic"]
table = {}
for D in doms:
    seen = vis.get(D, set()) | {D}
    row = {}
    for w, cs in words.items():
        row[w] = [f"{d}.{c}" for d, c in cs if d in seen]
    table[D] = row
res["table"] = table
res["summary"] = {D: {"2つ残る語": [w for w, v in row.items() if len(v) == 2], "1つに決まる語": [w for w, v in row.items() if len(v) == 1], "見えない語": [w for w, v in row.items() if len(v) == 0]} for D, row in table.items()}
os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results"), exist_ok=True)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "visible_context.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps(res["summary"], ensure_ascii=False, indent=1)); print(res["visible"])
