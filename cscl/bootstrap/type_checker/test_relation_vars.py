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

# (2) 現行の体系の包含・合成の法則
TT, O, Dm = T.build()
V = T.variables(O)
laws = T.law_rules(O)


def shape(l):
    A_, H = l["assume"], l["derive"]
    if l["require"] or len(H) != 1 or any(f.get("neg") or f.get("at") for f in A_ + H):
        return None
    ar = lambda f: tuple(f[k] for k in ("from", "to") if k in f)
    if len(A_) == 1 and len(ar(A_[0])) == 2 and len(ar(H[0])) == 2:
        x, y = ar(A_[0])
        if x in V and y in V and x != y and ar(H[0]) == (x, y):
            return "incl"
    if len(A_) == 2 and all(len(ar(f)) == 2 for f in A_ + H):
        (x, z), (z2, y), h = ar(A_[0]), ar(A_[1]), ar(H[0])
        if all(v in V for v in (x, z, y)) and z == z2 and len({x, y, z}) == 3 and h == (x, y):
            return "comp"
    return None


shapes = {lid: shape(l) for lid, l in laws}
sel = {lid for lid, s in shapes.items() if s}
base = TT.syntax_facts()
F1 = T.Facts(base)
bad1 = T.evaluate(laws, F1, V)

decls, n = [], 0
for lid, l in laws:
    if lid not in sel:
        continue
    r = lambda f: f["is"]
    if shapes[lid] == "incl":
        decls.append(("incl", (r(l["assume"][0]), r(l["derive"][0]))))
    else:
        n += 1
        d = f"cd{n}"
        decls += [("comp_l", (d, r(l["assume"][0]))), ("comp_m", (d, r(l["assume"][1]))), ("comp_t", (d, r(l["derive"][0])))]
univ = [("univ_incl", INCL), ("univ_comp", COMP)]
rest = [(lid, l) for lid, l in laws if lid not in sel]
F2 = T.Facts(list(base) + decls)
bad2 = T.evaluate(rest + univ, F2, V | V0)
heads = {T.atom(f)[1] for lid, l in laws if lid in sel for f in l["derive"]}
for h in sorted(heads):
    if F1.by.get(h, set()) != F2.by.get(h, set()):
        fails.append(f"導く文が違う: {h}（元 {len(F1.by.get(h, ()))} 件、全称法則 {len(F2.by.get(h, ()))} 件）")
if bad1 != bad2:
    fails.append("求める文の違反が違う")
print(f"現行の包含・合成の法則 {len(sel)} 本（包含 {sum(1 for s in shapes.values() if s == 'incl')}・合成 {sum(1 for s in shapes.values() if s == 'comp')}）→ 全称法則 2 本 + 宣言の文 {len(decls)} 件。導く関係 {len(heads)} 個")
if fails:
    print("\n".join(fails))
    sys.exit(1)
print("OK")
