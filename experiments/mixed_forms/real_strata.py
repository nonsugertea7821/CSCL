"""#271 結果 4: 型検査器の本物の層（T.strata）で、橋渡しの範囲ごとに、否定を通る循環（とその下流）に入る関係の数を数える。
使い方: python3 real_strata.py <expand_relation_vars を持つ checkout の根>。橋渡しの規則は、頭の項を持たない形（層の計算は関係だけを見る）。"""
import sys, collections
ROOT = sys.argv[1]   # 全称法則の展開（expand_relation_vars）を持つ型検査器の checkout（#269 のブランチ）
sys.path.insert(0, ROOT + "/cscl/bootstrap/type_checker")
import type_checker as T
TT, O, Dm = T.build(); V = T.variables(O) | {"rel_r"}
base_laws = T.law_rules(O)
facts0 = list(TT.syntax_facts())
ar = collections.defaultdict(set)
for _, l in base_laws:
    for k in ("assume", "derive", "require"):
        for f in l[k]:
            n, r, a = T.atom(f)
            if r and r not in V and r != "same": ar[r].add(len(a))
for rel, xs in facts0:
    ar[rel].add(len(xs))
rels2 = sorted(r for r, a in ar.items() if 2 in a); rels1 = sorted(r for r, a in ar.items() if 1 in a)
def A(r, *a, neg=False):
    d = {"is": r, "from": a[0]}
    if len(a) > 1: d["to"] = a[1]
    if neg: d["neg"] = True
    return d
BR = [("br_rf2", {"kind": "law_rule", "assume": [A("bridged2", "rel_r"), A("rel_r", "var1", "var2")], "derive": [A("fact_verb", "var1", "var2"), A("fact_from", "var1", "var2"), A("fact_to", "var1", "var2")], "require": []}),
      ("br_fr2", {"kind": "law_rule", "assume": [A("bridged2", "rel_r"), A("fact_from", "var1", "var2"), A("fact_to", "var1", "var3")], "derive": [A("rel_r", "var2", "var3")], "require": []}),
      ("br_rf1", {"kind": "law_rule", "assume": [A("bridged1", "rel_r"), A("rel_r", "var1")], "derive": [A("fact_verb", "var1", "var2"), A("fact_from", "var1", "var2")], "require": []}),
      ("br_fr1", {"kind": "law_rule", "assume": [A("bridged1", "rel_r"), A("fact_from", "var1", "var2")], "derive": [A("rel_r", "var2")], "require": []})]
def run(name, b2, b1):
    F = T.Facts(facts0 + [("bridged2", (r,)) for r in b2] + [("bridged1", (r,)) for r in b1])
    rules = base_laws + (BR if (b2 or b1) else [])
    ex, errs = T.expand_relation_vars(rules, F, V)
    st, bad = T.strata(ex)
    print(f"{name}: 橋渡し {len(b2)+len(b1)} 関係、展開後の規則 {len(ex)} 本、誤り {len(errs)}、層の最大 {max(st.values())}、循環に入る関係 {0 if not bad else len(bad)} {bad[:8] if bad else ''}", flush=True)
print("関係 2 項", len(rels2), "1 項", len(rels1))
heads = {T.atom(f)[1] for _, l in base_laws for f in l["derive"]}
neg_used = {T.atom(f)[1] for _, l in base_laws for f in l["assume"] if T.atom(f)[0]}
print("導く関係", len(heads), "否定の前提に使う関係", len(neg_used))
run("橋渡しなし", [], [])
run("橋渡し = r_ancestor", ["r_ancestor"], [])
run("橋渡し = 導く関係すべて（2 項）", [r for r in rels2 if r in heads], [r for r in rels1 if r in heads])
run("橋渡し = 否定の前提に使う関係", [r for r in rels2 if r in neg_used], [r for r in rels1 if r in neg_used])
run("橋渡し = すべての関係", rels2, rels1)

print("---- 層ごとの橋渡し")
base_ex, _e = T.expand_relation_vars(base_laws, T.Facts(facts0), V)
lv = collections.defaultdict(int)   # 基の関係も頭とみなした層（否定の前提は +1）
for _ in range(400):
    ch = False
    for _, l in base_ex:
        for h in l["derive"]:
            hr = T.atom(h)[1]
            for p in l["assume"]:
                n, r, _a = T.atom(p)
                need = lv[r] + (1 if (n or T.counted(p)) else 0)
                if need > lv[hr]: lv[hr] = need; ch = True
    if not ch: break
st0 = lv
level = {r: st0.get(r, 0) for r in set(rels1) | set(rels2)}
by = collections.defaultdict(list)
for r, k in level.items(): by[k].append(r)
for k in sorted(by):
    b2 = [r for r in by[k] if r in rels2]; b1 = [r for r in by[k] if r in rels1]
    run(f"層 {k} の全関係（{len(by[k])} 関係）", b2, b1)
run("層 0 と層 1", [r for r in rels2 if level[r] <= 1], [r for r in rels1 if level[r] <= 1])


