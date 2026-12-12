"""一意性の要請の経路の比較（README.md の手順）。`python3 run.py`。"""
import collections
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "uniform_x"))
sys.path.insert(0, str(HERE.parent / "l_meta_similarity"))
import x as X
import sources as S
from sim import uses
from x import isvar

UNIQ_REQ = {"same", "r_differ", "r_mod_differ"}


def to_rules():
    """213 本を (名前, 前提, 頭) にする。頭 = derive と、関係名に ! を付けた require。"""
    TT, O, V, laws, F0 = S.lib()
    out = {}
    for lid, l in laws:
        l2 = dict(l)
        l2["derive"] = list(l["derive"]) + [dict(f, **{"is": "!" + f["is"]}) for f in l["require"]]
        out[lid] = S.E.to_rule(lid, l2, V)
    return laws, out


def skel(rule, A={"R"}):
    return X._skeleton(rule, A)[0]


def part_a(laws, rules):
    uq = [lid for lid, l in laws if l["require"] and not l["derive"] and any(a["is"] in UNIQ_REQ for a in l["require"])]
    rows, groups = [], collections.OrderedDict()
    for lid in uq:
        l = dict(laws)[lid]
        r = rules[lid]
        sk = repr(skel(r))
        nvars = len({a for _, _, args in r[1] for a in args if isvar(a)} | {a for _, args in r[2] for a in args if isvar(a)})
        rows.append(dict(law=lid, n_assume=len(r[1]), n_vars=nvars, require=[a["is"] for a in l["require"]],
                         assume_rels=[a[1] for a in r[1]], caps=sorted(uses([r])), skeleton=sk))
        groups.setdefault(sk, []).append(lid)
    return dict(n=len(uq), rows=rows, groups=[dict(laws=v, skeleton=k) for k, v in groups.items()])


def shape(rule):
    _, p, h = rule
    return (len(p), len(h), tuple(len(a) for _, _, a in p), tuple(len(a) for _, a in h))


def side(tag, shp):
    n, m, pa, ha = shp
    prem, vs = [], []
    for i in range(n):
        vs.append((f"?s{i}", f"?r{i}", tuple(f"?x{i}_{k}" for k in range(pa[i]))))
    hv = [(f"?q{j}", tuple(f"?y{j}_{k}" for k in range(ha[j]))) for j in range(m)]
    prem.append((False, "rl_n", (tag, n, m)))
    for i in range(n):
        prem.append((False, "rl_p", (tag, i, vs[i][0], vs[i][1]) + vs[i][2]))
    for j in range(m):
        prem.append((False, "rl_h", (tag, j, hv[j][0]) + hv[j][1]))
    cls = ("sk", "cls", n, m) + tuple(x for v in vs for x in (v[0], v[1]) + v[2]) + tuple(x for v in hv for x in (v[0],) + v[1])
    return prem, cls


def b1_rules(shapes):
    out = []
    for k, shp in enumerate(sorted(shapes)):
        pa, _ = side("?a", shp)
        pb, _ = side("?b", shp)
        # ?b 側の変数は ?a 側と同じ名前を使う（同じ値で結ぶ）
        out.append((f"dup_b1_{k}", pa + pb + [(True, "same", ("?a", "?b"))], [("dup_law", ("?a", "?b"))]))
    return out


def b2_rules(shapes):
    out = []
    for k, shp in enumerate(sorted(shapes)):
        pa, cls = side("?a", shp)
        out.append((f"cls_b2_{k}", pa, [("law_class", ("?a", cls))]))
    ev = ("dup_b2", [(False, "law_class", ("?a", "?c")), (False, "law_class", ("?b", "?c")), (True, "same", ("?a", "?b"))], [("dup_law", ("?a", "?b"))])
    req = ("uniq_law", [(False, "law_class", ("?a", "?c")), (False, "law_class", ("?b", "?c"))], [("!same", ("?a", "?b"))])
    return out, ev, req


def key_of(facts, name):
    ks = []
    for r, xs in facts:
        if xs[0] == name:
            ks.append((r,) + tuple(xs[1:]))
    return tuple(sorted(ks, key=repr))


def pairs_of(W):
    return {tuple(sorted(p)) for p in W.by.get("dup_law", ())}


def sigma_s(rules):
    return sum(len(p) + len(h) for _, p, h in rules)


def part_b(rules):
    rl = list(rules.values())
    facts = X.struct_facts(rl)
    shapes = {shape(r) for r in rl}
    # 直接の判定
    byk = collections.defaultdict(list)
    for name in rules:
        byk[key_of(facts, name)].append(name)
    direct = {tuple(sorted((a, b))) for v in byk.values() for i, a in enumerate(v) for b in v[i + 1:]}
    # B1
    r1 = b1_rules(shapes)
    X.reset(); W1 = X.close(r1, facts); c1 = dict(X.COUNT)
    p1 = pairs_of(W1)
    # B2
    cl, ev, req = b2_rules(shapes)
    X.reset(); W2 = X.close(cl + [ev], facts); c2 = dict(X.COUNT)
    p2 = pairs_of(W2)
    AA = {"R"}
    sk_req = repr(skel(req)); 
    one = repr(skel(rules["one_structure"]))
    return dict(
        n_laws=len(rules), n_shapes=len(shapes), n_struct_facts=len(facts),
        direct_pairs=len(direct), direct_list=sorted(direct),
        b1=dict(n_rules=len(r1), sigma_s=sigma_s(r1), caps=sorted(uses(r1, facts)), pairs=len(p1), equal_direct=(p1 == direct), count=c1),
        b2=dict(n_rules=len(cl) + 1, n_shape_rules=len(cl), sigma_s=sigma_s(cl) + sigma_s([ev]), caps=sorted(uses(cl + [ev], facts)), pairs=len(p2), equal_direct=(p2 == direct), count=c2,
                req_skeleton_equals_one_structure=(sk_req == one), req_skeleton=sk_req, one_structure_skeleton=one),
    )


def rename(rule, name, mutate=False):
    _, p, h = rule
    f = lambda t: t + "x" if isvar(t) else t
    p2 = [(n, (r if not (mutate and i == 0) else r + "_m"), tuple(f(a) for a in ar)) for i, (n, r, ar) in enumerate(p)]
    h2 = [(r, tuple(f(a) for a in ar)) for r, ar in h]
    return (name, p2, h2)


def controls(rules):
    firsts = {}
    for name, r in rules.items():
        firsts.setdefault(shape(r), name)
    out = {}
    for tag, mutate in (("C1", False), ("C2", True)):
        w = dict(rules)
        expect = set()
        for k, (shp, name) in enumerate(sorted(firsts.items())):
            cn = ("copy_" if not mutate else "mut_") + str(k)
            w[cn] = rename(rules[name], cn, mutate)
            if not mutate:
                expect.add(tuple(sorted((name, cn))))
        res = part_b(w)
        out[tag] = dict(n_added=len(firsts), expected_pairs=len(expect), direct=res["direct_pairs"], b1_pairs=res["b1"]["pairs"], b1_equal_direct=res["b1"]["equal_direct"],
                        b2_pairs=res["b2"]["pairs"], b2_equal_direct=res["b2"]["equal_direct"], direct_equals_expected=(set(map(tuple, res["direct_list"])) == expect))
    return out


def main():
    laws, rules = to_rules()
    out = dict(a=part_a(laws, rules), b=part_b(rules), controls=controls(rules))
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "cells.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=list), encoding="utf-8")
    a, b = out["a"], out["b"]
    print("A: 法則", a["n"], "骨格の群", len(a["groups"]))
    for g in a["groups"]:
        print("  ", g["laws"])
    print("B: 法則", b["n_laws"], "形", b["n_shapes"], "構造の事実", b["n_struct_facts"], "直接の判定の組", b["direct_pairs"])
    print("  B1", {k: v for k, v in b["b1"].items()})
    print("  対照", out["controls"])
    print("  B2", {k: v for k, v in b["b2"].items() if k not in ("req_skeleton", "one_structure_skeleton")})


if __name__ == "__main__":
    main()
