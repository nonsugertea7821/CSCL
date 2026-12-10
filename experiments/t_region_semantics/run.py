"""領域の意味論の案を、ライブラリ全体で、現在の分割 S と比べる。使い方: python -I run.py"""
import contextlib, io, json, os, sys
from itertools import combinations
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../cscl/bootstrap/type_checker"))
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as T
O = T.load(T.root_name())
for _, name in T.register_domains(O):
    T.merge_domain(name, O)
N = O["nodes"]
DROP = ("display", "gloss")


def S():
    return T.sig_classes(N)


def canon(x, cls):
    """値を、ノードへの参照を領域の番号に置き換えて、順序と重複を区別しない形にする。"""
    if isinstance(x, str):
        return f"<{cls[x]}>" if x in N else json.dumps(x, ensure_ascii=False)
    if isinstance(x, dict):
        return "{" + ",".join(f"{json.dumps(k)}:{canon(v, cls)}" for k, v in sorted(x.items())) + "}"
    if isinstance(x, list):
        return "[" + ",".join(sorted(set(canon(v, cls) for v in x))) + "]"
    return json.dumps(x, default=str)


def own(n, cls):
    """ノードの、extends 以外の項目を、制約の集合にする（mod は1つずつ）。"""
    out = set()
    for k, v in N[n].items():
        if k in DROP or k == "extends":
            continue
        if k == "mod":
            for m in (v if isinstance(v, list) else [v]):
                out.add(("mod", canon(m, cls)))
        else:
            out.add((k, canon(v, cls)))
    return out


def chain(n):
    seen, x = [], n
    while x in N and x not in seen:
        seen.append(x)
        e = N[x].get("extends")
        x = e if isinstance(e, str) else None
    return seen


def refine(keyf):
    cls = {q: 0 for q in N}
    n = 1
    while True:
        keys = {q: (cls[q], keyf(q, cls)) for q in N}
        ids = {k: i for i, k in enumerate(sorted(set(keys.values()), key=repr))}
        cls = {q: ids[keys[q]] for q in N}
        if len(ids) == n:
            return cls
        n = len(ids)


def R1(q, cls):   # 祖先の鎖の制約の集合（祖先の名前は領域を決めない）
    pool = set()
    for a in chain(q):
        pool |= own(a, cls)
    return tuple(sorted(pool))


def R2(q, cls):   # 直接の親の領域と、自分の制約の集合
    e = N[q].get("extends")
    return (cls[e] if isinstance(e, str) and e in N else None, tuple(sorted(own(q, cls))))


def R3():   # 世界の外延: 個体のうち、そのノードの種類に属するもの
    inds = O["individuals"]
    ext = {q: frozenset(i for i, v in inds.items() if isinstance(v, dict) and isinstance(v.get("is"), str)
                        and v["is"] in N and T_is_a(v["is"], q)) for q in N}
    ids = {k: i for i, k in enumerate(sorted(set(ext.values()), key=lambda s: sorted(s)))}
    return {q: ids[ext[q]] for q in N}


def T_is_a(x, a):
    return a in chain(x)


def compare(name, X, S_):
    qs = sorted(N)
    coarser = [(p, q) for p, q in combinations(qs, 2) if X[p] == X[q] and S_[p] != S_[q]]
    finer = [(p, q) for p, q in combinations(qs, 2) if X[p] != X[q] and S_[p] == S_[q]]
    return dict(name=name, classes=len(set(X.values())), coarser_pairs=len(coarser), finer_pairs=len(finer),
                coarser_examples=coarser[:6], finer_examples=finer[:6])


if __name__ == "__main__":
    S_ = S()
    res = [dict(name="S", classes=len(set(S_.values())), coarser_pairs=0, finer_pairs=0,
                coarser_examples=[], finer_examples=[]),
           compare("R1", refine(R1), S_), compare("R2", refine(R2), S_), compare("R3", R3(), S_)]
    json.dump(dict(nodes=len(N), results=res), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/summary.json"), "w"),
              ensure_ascii=False, indent=1)
    print("ノード", len(N))
    for r in res:
        print(r["name"], "類", r["classes"], "Sより粗い組", r["coarser_pairs"], "Sより細かい組", r["finer_pairs"])
        for e in r["coarser_examples"][:4]: print("  粗:", e)
        for e in r["finer_examples"][:4]: print("  細:", e)
