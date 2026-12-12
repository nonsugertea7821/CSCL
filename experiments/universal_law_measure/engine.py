"""実験用の評価（型検査器とは別）。前提の関係の位置に変数を置ける（'?' で始まる名前が変数）。
導く側に内容で決める個体 ('sk', 関係, 引数...) を置ける。否定の前提（変数が束縛済み）を持てる。素朴な不動点。
文: (否定, 関係, 引数の並び)。規則: (名前, 前提の並び, 導く文の並び)。"""
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
import type_checker as T


def isvar(t):
    return isinstance(t, str) and t.startswith("?")


def ground(t, b):
    if isinstance(t, tuple):
        return tuple(ground(x, b) for x in t)
    return b[t] if isvar(t) else t


def holds(F, rel, xs):
    if rel == "same":
        return xs[0] == xs[1]
    return F.has(rel, xs)


def match(prem, i, F, b):
    if i == len(prem):
        yield b
        return
    neg, rel, args = prem[i]
    if neg:
        if not holds(F, ground(rel, b), tuple(ground(a, b) for a in args)):
            yield from match(prem, i + 1, F, b)
        return
    rels = [ground(rel, b)] if (not isvar(rel) or rel in b) else list(F.by)
    for r in rels:
        pat = tuple((ground(a, b) if (not isvar(a) or a in b) else None) for a in args)
        for xs in list(F.find(r, pat)):
            nb = dict(b)
            if isvar(rel) and rel not in b:
                nb[rel] = r
            ok = True
            for a, x in zip(args, xs):
                if isvar(a) and a not in nb:
                    nb[a] = x
                elif isvar(a) and nb[a] != x:
                    ok = False
                    break
            if ok:
                yield from match(prem, i + 1, F, nb)


def order(prem):
    return sorted(prem, key=lambda p: 1 if p[0] else 0)


def run(rules, F):
    """増えなくなるまで当てはめる。戻り値: 足した文の数。"""
    total = 0
    rs = [(n, order(p), h) for n, p, h in rules]
    while True:
        new = set()
        for _, prem, heads in rs:
            for b in match(prem, 0, F, {}):
                for rel, args in heads:
                    new.add((ground(rel, b), tuple(ground(a, b) for a in args)))
        added = [(r, xs) for r, xs in new if not F.has(r, xs)]
        if not added:
            return total
        for r, xs in added:
            F.add(r, xs)
        total += len(added)


def violations(prem, reqs, F):
    """前提を満たし、求める文が成り立たない束縛（前提の変数の並びの値の組）の集合。"""
    out = set()
    prem = order(prem)
    for b in match(prem, 0, F, {}):
        for neg, rel, args in reqs:
            ok = holds(F, ground(rel, b), tuple(ground(a, b) for a in args))
            if ok == neg:
                out.add((tuple(b[k] for k in sorted(b)), (neg, ground(rel, b), tuple(ground(a, b) for a in args))))
    return out


def copy_facts(F):
    return T.Facts([(r, xs) for r, s in F.by.items() for xs in s])


def to_rule(name, l, V):
    """型検査器の法則（law_rule）を実験用の規則に直す。変数は '?' を付ける。"""
    def at(f):
        neg, rel, args = T.atom(f)
        return (bool(neg), rel, tuple(("?" + a if a in V else a) for a in args))
    return (name, [at(f) for f in l["assume"]], [(a[1], a[2]) for a in map(at, l["derive"])])


def reify_rule(name, prem, heads):
    """案 B: 規則の各文を、内容で決める個体の 3 つの文（fact_verb・fact_from・fact_to）に機械的に直す。"""
    out_prem, k = [], 0
    for neg, rel, args in prem:
        if rel == "same":
            out_prem.append((neg, rel, args))
        elif neg:
            out_prem.append((True, "fact_verb", (("sk", rel) + tuple(args), rel)))
        else:
            f = f"?f{k}"; k += 1
            out_prem.append((False, "fact_verb", (f, rel)))
            for pos, nm in zip(args, ("fact_from", "fact_to")):
                out_prem.append((False, nm, (f, pos)))
    out_heads = []
    for rel, args in heads:
        sk = ("sk", rel) + tuple(args)
        out_heads.append(("fact_verb", (sk, rel)))
        for pos, nm in zip(args, ("fact_from", "fact_to")):
            out_heads.append((nm, (sk, pos)))
    return (name, out_prem, out_heads)


def reify_facts(F, rels=None):
    out = T.Facts()
    for r, s in F.by.items():
        if rels is not None and r not in rels:
            continue
        for xs in s:
            sk = ("sk", r) + tuple(xs)
            out.add("fact_verb", (sk, r))
            for pos, nm in zip(xs, ("fact_from", "fact_to")):
                out.add(nm, (sk, pos))
    return out


def unreify(F, rel):
    return {tuple(sk[2:]) for (sk, r) in F.by.get("fact_verb", ()) if r == rel}


def sentences(rules):
    """規則を書く文の数（前提・導く文）。"""
    return sum(len(p) + len(h) for _, p, h in rules)
