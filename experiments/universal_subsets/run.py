#!/usr/bin/env python3
"""量化の範囲 4 項の組み合わせの測定（README.md の手順）。使い方: python3 -I run.py p5。判定はしない。
P5 の部分閉包の試験: 46 本（包含 26・合成 20）だけが導く 12 の関係を空にした世界から、案の形で閉じて、元の集合に戻るか。"""
import itertools, json, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "universal_law_measure"))
import engine as E
import run as R
T = E.T
RES = HERE / "results"; RES.mkdir(exist_ok=True)


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str), encoding="utf-8")


def nf(F):
    return sum(len(v) for v in F.by.values())


def nr(F):
    return sum(1 + len(xs) for v in F.by.values() for xs in v)


INCL_U = ("u_incl", [(False, "incl", ("?R", "?S")), (False, "?R", ("?x", "?y"))], [("?S", ("?x", "?y"))])
COMP_U = ("u_comp", [(False, "comp1", ("?d", "?R")), (False, "comp2", ("?d", "?S")), (False, "comp3", ("?d", "?T")),
                     (False, "?R", ("?x", "?z")), (False, "?S", ("?z", "?y"))], [("?T", ("?x", "?y"))])


def meta_rules():
    out = list(R.META0)
    for name, prem, heads in R.META1:
        if name == "comp":
            heads = [("comp1", ("?h", "?R")), ("comp2", ("?h", "?S")), ("comp3", ("?h", "?T"))]
        out.append((name, prem, heads))
    return out


def setup():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    shapes = {lid: R.py_shape(l, V) for lid, l in laws}
    f1 = sorted(l for l, s in shapes.items() if s == "incl"); f2 = sorted(l for l, s in shapes.items() if s == "comp")
    S46 = set(f1) | set(f2)
    rules46 = [E.to_rule(lid, l, V) for lid, l in laws if lid in S46]
    heads = {h[0] for _, _, hs in rules46 for h in hs}
    others = {T.atom(f)[1] for lid, l in laws if lid not in S46 for f in l["derive"]}
    only46 = sorted(heads - others)
    prem = {a[1] for _, p, _ in rules46 for a in p}
    F0 = T.Facts(TT.syntax_facts()); T.evaluate(laws, F0, V)
    W0 = T.Facts([(r, xs) for r in prem | heads for xs in F0.by.get(r, ()) if r not in only46])
    inc_py, comp_py = R.decls(T, O, f1, f2)
    decl = T.Facts()
    for a, b, lid in inc_py:
        decl.add("incl", (a, b))
    for a, b, c, lid in comp_py:
        d = ("d", lid)
        decl.add("comp1", (d, a)); decl.add("comp2", (d, b)); decl.add("comp3", (d, c))
    expect = {h: set(F0.by.get(h, ())) for h in only46}
    return dict(O=O, V=V, rules46=rules46, only46=only46, W0=W0, decl=decl, expect=expect, SF=R.struct_facts(O, V), n_inc=len(inc_py), n_comp=len(comp_py))


def cell(S, X):
    """S ⊆ {R, F, L}。戻り値: 出力が元と同じか、σ、秒。"""
    Rr, Ff, Ll = "R" in S, "F" in S, "L" in S
    t0 = time.time()
    orig = X["rules46"]
    univ = [INCL_U, COMP_U]
    meta = meta_rules()
    rt = (lambda r: E.reify_rule(*r)) if Ff else (lambda r: r)
    W0 = X["W0"]
    # 世界
    store = E.reify_facts(W0) if Ff else E.copy_facts(W0)
    n_decl_sent = 0
    if Ll:
        SF = E.reify_facts(X["SF"]) if Ff else E.copy_facts(X["SF"])
        for f in (SF.by if True else {}):
            for xs in SF.by[f]:
                store.add(f, xs)
        E.run([rt(m) for m in meta[:len(R.META0)]], store)
        E.run([rt(m) for m in meta[len(R.META0):]], store)
    elif Rr:
        D = E.reify_facts(X["decl"]) if Ff else X["decl"]
        for f in D.by:
            for xs in D.by[f]:
                store.add(f, xs)
        n_decl_sent = nr(X["decl"]) if Ff else nf(X["decl"])
    rules = [rt(u) for u in univ] if Rr else [rt(o) for o in orig]
    E.run(rules, store)
    got = {}
    for h in X["only46"]:
        got[h] = E.unreify(store, h) if Ff else set(store.by.get(h, ()))
    same = all(got[h] == X["expect"][h] for h in X["only46"])
    # σ
    sig_L = len(rules) + (len(orig) if (Ll and Rr) else 0) + (len(meta) if Ll else 0)
    sig_S = E.sentences(rules) + (E.sentences([rt(o) for o in orig]) if (Ll and Rr) else 0) + (E.sentences([rt(m) for m in meta]) if Ll else 0)
    sig_F = (nr(store) if Ff else nf(store))
    return dict(subset="".join(sorted(S)) or "∅", same=same, sigma=dict(L=sig_L, S=sig_S, D=0 if Ll else n_decl_sent, W=len(S), F=sig_F), seconds=round(time.time() - t0, 1),
                derived=sum(len(v) for v in got.values()))


def cmd_p5():
    X = setup()
    out = {}
    for k in range(0, 4):
        for S in itertools.combinations("RFL", k):
            c = cell(set(S), X)
            out[c["subset"]] = c
            print(c)
    dump("p5_cells", dict(only46=X["only46"], expected=sum(len(v) for v in X["expect"].values()), cells=out))


if __name__ == "__main__":
    {"p5": cmd_p5}[sys.argv[1]]()
