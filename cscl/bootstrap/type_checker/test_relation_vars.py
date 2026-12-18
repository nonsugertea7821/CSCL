"""関係の位置に変数を持つ全称法則（包含・合成）の展開の回帰検査（ADR 0014）。
(1) 小さな例で、展開した規則が関係が定数の規則になること、宣言のない変数・導かれる宣言の関係が誤りになること。
(2) 現行の体系の包含・合成の法則を、宣言の文と 2 本の全称法則に直しても、導く文の集合が同じであること。
使い方: python cscl/bootstrap/type_checker/test_relation_vars.py"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import type_checker as T

fails = []


def A(r, a, b, neg=False):
    d = {"is": r, "from": a, "to": b}
    if neg:
        d["neg"] = True
    return d


def L(assume, derive, require=()):
    return {"kind": "law_rule", "assume": list(assume), "derive": list(derive), "require": list(require)}


V0 = {"rr", "ss", "tt", "d", "x", "y", "z"}
INCL = L([A("incl", "rr", "ss"), A("rr", "x", "y")], [A("ss", "x", "y")])
COMP = L([A("comp_l", "d", "rr"), A("comp_m", "d", "ss"), A("comp_t", "d", "tt"), A("rr", "x", "z"), A("ss", "z", "y")], [A("tt", "x", "y")])

# (1) 小さな例
F = T.Facts([("incl", ("p", "q")), ("incl", ("q", "r")), ("comp_l", ("d1", "p")), ("comp_m", ("d1", "p")), ("comp_t", ("d1", "p")), ("p", ("a", "b")), ("p", ("b", "c"))])
out, errs = T.expand_relation_vars([("incl_law", INCL), ("comp_law", COMP)], F, V0)
if errs or sorted(l for l, _ in out) != ["comp_law[p,p,p]", "incl_law[p,q]", "incl_law[q,r]"]:
    fails.append(f"展開した規則が期待と違う: {[l for l, _ in out]} {errs}")
if T.evaluate([("incl_law", INCL), ("comp_law", COMP)], F, V0) != [] or not F.has("r", ("a", "b")) or not F.has("p", ("a", "c")):
    fails.append("展開した規則が導く文が期待と違う")
_, errs = T.expand_relation_vars([("no_decl", L([A("rr", "x", "y")], [A("ss", "x", "y")]))], T.Facts(), V0)
if not errs:
    fails.append("宣言の前提のない関係の変数が、誤りにならない")
_, errs = T.expand_relation_vars([("derived_decl", INCL), ("make_decl", L([A("p", "x", "y")], [A("incl", "x", "y")]))], T.Facts(), V0)
if not errs:
    fails.append("導かれる関係を宣言に使っても、誤りにならない")

# (2) 現行の体系の包含・合成の法則（ontology の rel_include・rel_compose と、各領域の宣言の文）。
# 宣言の文から、関係が定数の規則を、expand_relation_vars を使わずに作り直し、全称法則の評価と導く文・違反が同じことを見る。
TT, O, Dm = T.build()
V = T.variables(O)
laws = dict(T.law_rules(O))
decl = [(f, l["decl"]) for _, l in laws.items() for f in l["decl"]]
incl = [(T.short(f["from"]), T.short(f["to"])) for f, _ in decl if f["is"] in ("incl", "syntax.incl", "ontology.incl")]
byname = {}
for f, _ in decl:
    rel = T.short(f["is"])
    if rel in ("comp_l", "comp_m", "comp_t"):
        byname.setdefault(f["from"], {})[rel] = T.short(f["to"])
explicit = []
for k, (a, b) in enumerate(incl):
    explicit.append((f"incl{k}", L([A(a, "var1", "var2")], [A(b, "var1", "var2")])))
for k, (name, d) in enumerate(sorted(byname.items())):
    explicit.append((f"comp{k}", L([A(d["comp_l"], "var1", "var3"), A(d["comp_m"], "var3", "var2")], [A(d["comp_t"], "var1", "var2")])))
univ = {lid: laws[lid] for lid in ("rel_include", "rel_compose")}
rest = [(lid, l) for lid, l in laws.items() if lid not in univ]
base = TT.syntax_facts()
F1 = T.Facts(base)
bad1 = T.evaluate(list(laws.items()), F1, V)
F2 = T.Facts(base)
bad2 = T.evaluate(rest + explicit, F2, V)
heads = {T.atom(f)[1] for _, l in explicit for f in l["derive"]}
for h in sorted(heads):
    if F1.by.get(h, set()) != F2.by.get(h, set()):
        fails.append(f"導く文が違う: {h}（全称法則 {len(F1.by.get(h, ()))} 件、定数の規則 {len(F2.by.get(h, ()))} 件）")
if bad1 != bad2:
    fails.append("求める文の違反が違う")
if not (incl and byname):
    fails.append("宣言の文が、体系に 1 件もない")
print(f"全称法則 {len(univ)} 本 + 宣言の文 {len(decl)} 件（包含 {len(incl)}・合成 {len(byname)}）。展開した規則 {len(explicit)} 本と、導く関係 {len(heads)} 個の文・違反が同じか比べた")
if fails:
    print("\n".join(fails))
    sys.exit(1)
print("OK")
