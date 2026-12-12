#!/usr/bin/env python3
"""ADR 0013 の数え上げの限界の洗い直し（README.md の手順）。使い方: python3 -I run.py e1|e2|e3|e4。判定はしない。"""
import copy, itertools, json, sys, time, importlib.util
from collections import Counter, defaultdict
from pathlib import Path
HERE = Path(__file__).resolve().parent
RES = HERE / "results"; RES.mkdir(exist_ok=True)
sys.path.insert(0, str(HERE.parent / "universal_law_measure"))
spec = importlib.util.spec_from_file_location("subsets_run", HERE.parent / "universal_subsets" / "run.py")
SR = importlib.util.module_from_spec(spec); spec.loader.exec_module(SR)
E, R, T = SR.E, SR.R, SR.T


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str))


def core(l, V=None):
    """法則の同一性: 変数の付け替え（出てきた順の番号）を除いて同じ前提・導く文・関係名。"""
    num = {}
    def f2(f):
        return tuple((k, v if k == "is" else num.setdefault(v, len(num)) if isinstance(v, str) and v.startswith("var") else v) for k, v in sorted(f.items()))
    return (tuple(f2(f) for f in l["assume"]), tuple(f2(f) for f in l["derive"]), tuple(map(repr, l.get("require", []))), tuple(map(repr, l.get("govern", []))))


# ---------------------------------------------------------------- E1
def cmd_e1():
    X = SR.setup()
    O, V = X["O"], X["V"]
    laws = dict(T.law_rules(O))
    ids46 = [r[0] for r in X["rules46"]]
    inc_py, comp_py = R.decls(T, O, [l for l in ids46 if R.py_shape(laws[l], V) == "incl"], [l for l in ids46 if R.py_shape(laws[l], V) == "comp"])
    tmpl_i = next(laws[l] for l in ids46 if R.py_shape(laws[l], V) == "incl")
    tmpl_c = next(laws[l] for l in ids46 if R.py_shape(laws[l], V) == "comp")
    gen = {}
    # 全称法則（包含: R(x,y) ⊢ S(x,y)、合成: R(x,z)・S(z,y) ⊢ T(x,y)）に、宣言を代入して、law_rule を作る
    for a, b, lid in inc_py:
        l = copy.deepcopy(tmpl_i); l["assume"][0]["is"] = a; l["derive"][0]["is"] = b; gen["g_" + lid] = l
    for a, b, c, lid in comp_py:
        l = copy.deepcopy(tmpl_c); l["assume"][0]["is"] = a; l["assume"][1]["is"] = b; l["derive"][0]["is"] = c; gen["g_" + lid] = l
    same_laws = sum(1 for lid in ids46 if core(gen["g_" + lid]) == core(laws[lid]))
    W = T.Facts([(r, xs) for r, s in X["W0"].by.items() for xs in s])
    SR.reset(); t0 = time.time()
    T.evaluate(list(gen.items()), W, V)
    steps = dict(SR.COUNT)
    got = {h: set(W.by.get(h, ())) for h in X["only46"]}
    same = all(got[h] == X["expect"][h] for h in X["only46"])
    out = dict(generated=len(gen), generated_equal_original=same_laws, closure_equal=same, derived=sum(len(v) for v in got.values()), relations=len(X["only46"]),
               steps=steps, seconds=round(time.time() - t0, 1), world_facts=SR.nf(X["W0"]))
    dump("e1", out); print(out)


# ---------------------------------------------------------------- E2
def sig(l, V):
    """型の署名: 前提・導く文の並びで、関係名を ``REL`` にし、変数を出てきた順に番号にしたもの。定数の引数と、否定・at は残す。"""
    num = {}
    def arg(a):
        if a in V:
            return num.setdefault(a, len(num))
        return ("const", a)
    def atom(f):
        neg, rel, args = T.atom(f)
        return (bool(neg), bool(f.get("at")), "REL", tuple(arg(a) for a in args))
    return (tuple(atom(f) for f in l["assume"]), tuple(atom(f) for f in l["derive"]), len(l.get("require", [])), len(l.get("govern", [])))


def cmd_e2():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    groups = defaultdict(list)
    for lid, l in laws:
        groups[sig(l, V)].append(lid)
    sizes = sorted((len(v) for v in groups.values()), reverse=True)
    sh = {lid: R.py_shape(l, V) for lid, l in laws}
    incl = sorted(l for l, s in sh.items() if s == "incl"); comp = sorted(l for l, s in sh.items() if s == "comp")
    fam = [v for v in groups.values() if len(v) >= 2]
    top = sorted(groups.items(), key=lambda kv: -len(kv[1]))[:12]
    out = dict(laws=len(laws), signatures=len(groups), sizes_top=sizes[:15], singleton_signatures=sum(1 for s in sizes if s == 1),
               laws_in_families_ge2=sum(len(v) for v in fam), families_ge2=len(fam), incl=len(incl), comp=len(comp),
               covered_by_incl_comp=len(incl) + len(comp),
               top=[dict(size=len(v), example=v[:3], premises=len(k[0]), neg=[a[0] for a in k[0]], derive=len(k[1]), require=k[2]) for k, v in top])
    dump("e2", out); print(json.dumps({k: v for k, v in out.items() if k != "top"}, ensure_ascii=False)); 
    for t in out["top"]: print(t)


if __name__ == "__main__":
    {"e1": cmd_e1, "e2": cmd_e2}[sys.argv[1]]()
