"""表示語の文を除いた世界で、法則の導出と違反が変わるかを調べる。使い方: python -I experiments/display_removal_laws/erase_display.py（リポジトリの根から）。"""
import os, sys, json, collections
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker"))
os.chdir(ROOT)
import type_checker as T

r = T.build(); Tt = r[0] if isinstance(r, tuple) else r
laws = Tt.O["laws"]; rules = T.law_rules(Tt.O); V = T.variables(Tt.O)
facts = list(Tt.syntax_facts())
res = {"world_facts": len(facts), "display_facts": sum(1 for f in facts if f[0] == "display")}
reads = {lid: sorted({p for p in ("assume", "derive", "require", "govern") for f in l[p] if T.atom(f)[1] == "display"}) for lid, l in laws.items()}
res["laws_total"] = len(laws); res["rules_total"] = len(rules)
res["laws_reading_display"] = {k: v for k, v in reads.items() if v}


def closure(items):
    F = T.Facts(items)
    viol = T.evaluate(rules, F, V)
    return F, viol


def key(v):
    lid, b, f = v
    return (lid, json.dumps(b, sort_keys=True, default=str), json.dumps(f, sort_keys=True, default=str))


def compare(name, A, B):
    FA, vA = closure(A); FB, vB = closure(B)
    rels = set(FA.by) | set(FB.by)
    diff_rels = sorted(r for r in rels if r != "display" and FA.by[r] != FB.by[r])
    sa, sb = {key(v) for v in vA}, {key(v) for v in vB}
    only_a = sorted({k[0] for k in sa - sb}); only_b = sorted({k[0] for k in sb - sa})
    return {"relations_differing_off_display": diff_rels, "violations_A": len(vA), "violations_B": len(vB),
            "violation_laws_only_in_A": only_a, "violation_laws_only_in_B": only_b,
            "derived_facts_A": sum(len(x) for x in FA.by.values()), "derived_facts_B": sum(len(x) for x in FB.by.values())}


noDisp = [f for f in facts if f[0] != "display"]
res["F_vs_Fminus"] = compare("F vs F-", facts, noDisp)
v1 = [(f[0], (f[1][0], "id:" + f[1][0])) if f[0] == "display" else f for f in facts]
res["F_vs_V1"] = compare("F vs V1", facts, v1)
os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results"), exist_ok=True)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "erase_display.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False, indent=1))
