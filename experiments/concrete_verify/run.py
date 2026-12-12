#!/usr/bin/env python3
"""前例ごとの具体と具体間の共通性の検証（README.md の手順）。使い方: python3 -I run.py v4。判定はしない。"""
import copy, itertools, json, random, sys, time, importlib.util
from collections import Counter, defaultdict
from pathlib import Path
HERE = Path(__file__).resolve().parent
RES = HERE / "results"; RES.mkdir(exist_ok=True)
sys.path.insert(0, str(HERE.parent / "universal_law_measure"))
spec = importlib.util.spec_from_file_location("subsets_run", HERE.parent / "universal_subsets" / "run.py")
SR = importlib.util.module_from_spec(spec); spec.loader.exec_module(SR)
E, R, T = SR.E, SR.R, SR.T
POS = {"from", "to", "new"}
NW = 200


def match_x(prem, i, F, b):
    """E.match と同じ。否定の前提に、束縛されていない変数があるときは、型検査器の `_match` と同じに、その位置を任意として、一致する文がないことを求める。"""
    if i == len(prem):
        yield b
        return
    neg, rel, args = prem[i]
    if neg:
        if rel == "same":
            if not E.holds(F, rel, tuple(E.ground(a, b) for a in args)):
                yield from match_x(prem, i + 1, F, b)
            return
        r = E.ground(rel, b)
        pat = tuple((E.ground(a, b) if (not E.isvar(a) or a in b) else None) for a in args)
        if next(iter(F.find(r, pat)), None) is None:
            yield from match_x(prem, i + 1, F, b)
        return
    rels = [E.ground(rel, b)] if (not E.isvar(rel) or rel in b) else list(F.by)
    for r in rels:
        pat = tuple((E.ground(a, b) if (not E.isvar(a) or a in b) else None) for a in args)
        for xs in list(F.find(r, pat)):
            nb = dict(b)
            if E.isvar(rel) and rel not in b:
                nb[rel] = r
            ok = True
            for a, x in zip(args, xs):
                if E.isvar(a) and a not in nb:
                    nb[a] = x
                elif E.isvar(a) and nb[a] != x:
                    ok = False
                    break
            if ok:
                yield from match_x(prem, i + 1, F, nb)


E.match = match_x


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str))


def law_parts(lid, l, V):
    """法則を、前提（否定・関係・引数）、導く文、求める文に直す。変数は '?' を付ける。"""
    def at(f):
        neg, rel, args = T.atom(f)
        return (bool(neg), rel, tuple(("?" + a if a in V else a) for a in args))
    return dict(lid=lid, prem=[at(f) for f in l["assume"]], heads=[(a[1], a[2]) for a in map(at, l["derive"])], reqs=[at(f) for f in l["require"]])


def has_pos(p):
    return any(a in POS for part in (p["prem"], p["reqs"], [(False, r, a) for r, a in p["heads"]]) for _, _, args in part for a in args)


def abstract(p, with_rel):
    """位置の名前（と、with_rel のとき関係名）を変数にした規則と、宣言の組（位置の値の並び・関係名の並び）、署名を返す。"""
    pos_map, rel_map = {}, {}
    def aa(a):
        if a in POS:
            return pos_map.setdefault(a, f"?p{len(pos_map) + 1}")
        return a
    def ar(r):
        if with_rel and r != "same":
            return rel_map.setdefault(r, f"?R{len(rel_map) + 1}")
        return r
    prem = [(n, ar(r), tuple(aa(a) for a in args)) for n, r, args in p["prem"]]
    heads = [(ar(r), tuple(aa(a) for a in args)) for r, args in p["heads"]]
    reqs = [(n, ar(r), tuple(aa(a) for a in args)) for n, r, args in p["reqs"]]
    return prem, heads, reqs, tuple(pos_map), tuple(rel_map)


def viols(prem, reqs, F):
    """前提を満たす束縛 b のうち、求める文が成り立たないもの: (b, 求める文)。"""
    for b in E.match(E.order(prem), 0, F, {}):
        for neg, rel, args in reqs:
            ok = E.holds(F, E.ground(rel, b), tuple(E.ground(a, b) for a in args))
            if ok == neg:
                yield b, (neg, E.ground(rel, b), tuple(E.ground(a, b) for a in args))


def cmd_v4():
    TT, O, V = R.load()
    laws = T.law_rules(O)
    parts = {lid: law_parts(lid, l, V) for lid, l in laws}
    S = sorted(lid for lid, p in parts.items() if has_pos(p))
    # (b) 位置の名前の定数を持つ法則の数を、前例ごとに数える
    f1 = {lid for lid, l in laws if R.py_shape(l, V) == "incl"}; f2 = {lid for lid, l in laws if R.py_shape(l, V) == "comp"}
    placed = {lid for lid in parts if lid.startswith("placed_")}
    req = {lid for lid, p in parts.items() if p["reqs"]}
    cat = {lid: ("P1" if lid in placed else "P2" if lid in req else "他") for lid in S}
    p5pos = [lid for lid in S if lid in f1 | f2]
    out = dict(laws=len(laws), with_position_constants=len(S), by_category=dict(Counter(cat.values())), p5_with_position=len(p5pos))
    # 元の形
    F0 = T.Facts(TT.syntax_facts()); T.evaluate(laws, F0, V)
    heads_S = {r for lid in S for r, _ in parts[lid]["heads"]}
    heads_other = {r for lid, p in parts.items() if lid not in S for r, _ in p["heads"]}
    only = sorted(heads_S - heads_other)
    used = {r for lid in S for _, r, _ in parts[lid]["prem"]} | {r for lid in S for _, r, _ in parts[lid]["reqs"]} | heads_S
    W0 = T.Facts([(r, xs) for r in used if r not in only and r != "same" for xs in F0.by.get(r, ())])
    expect = {h: set(F0.by.get(h, ())) for h in only}
    out.update(only_derived_relations=len(only), world_sentences=SR.nf(W0), expected_derived=sum(len(v) for v in expect.values()))
    orig_rules = [(lid, parts[lid]["prem"], parts[lid]["heads"]) for lid in S if parts[lid]["heads"]]
    # 世界: 実データと、乱数の摂動の 6 世界
    rng = random.Random(20261212)
    rels_inv = sorted({r for lid in S for _, r, _ in parts[lid]["prem"] if r != "same" and r not in only})
    allvals = sorted({x for r in rels_inv for xs in W0.by.get(r, ()) for x in xs}, key=repr)
    items0 = sorted(((r, xs) for r, s in W0.by.items() for xs in s), key=repr)
    reqrels = sorted({r for lid in S for _, r, _ in parts[lid]["reqs"] if r != "same" and r not in only})
    worlds = [E.copy_facts(W0)]
    for _ in range(NW - 1):
        items = list(items0)
        for _ in range(rng.randint(1, 30)):   # 前提に使う関係へ、その関係の各位置にすでにある値から、文を足す
            r = rng.choice(rels_inv)
            if W0.by.get(r):
                cols = list(zip(*sorted(W0.by[r], key=repr)))
                items.append((r, tuple(rng.choice(sorted(set(c), key=repr)) for c in cols)))
        for _ in range(rng.randint(0, 3)):   # 求める文の関係から、文を 1〜3 個除く（違反を作る）
            cand = [i for i, (r, _) in enumerate(items) if r in reqrels]
            if cand:
                items.pop(rng.choice(cand))
        worlds.append(T.Facts(items))
    # 元の結果
    def run_orig(W):
        W = E.copy_facts(W); E.run(orig_rules, W)
        v = {}
        for lid in S:
            if parts[lid]["reqs"]:
                v[lid] = {(tuple(b[k] for k in sorted(b)), r) for b, r in viols(parts[lid]["prem"], parts[lid]["reqs"], W)}
        return {h: set(W.by.get(h, ())) for h in only}, v
    SR.reset(); ref = [run_orig(W) for W in worlds]; out['orig_steps'] = dict(SR.COUNT)
    out["worlds_with_violation"] = sum(1 for _, v in ref if any(v.values())); out["worlds_derived_differs_from_real"] = sum(1 for d, _ in ref if d != ref[0][0]); out["violations_total"] = sum(len(x) for _, v in ref for x in v.values())
    out["worlds"] = len(worlds); out["violating_laws_orig"] = sum(1 for lid in S if parts[lid]["reqs"] and any(r[1].get(lid) for r in ref))
    forms = {}
    for name, with_rel in (("P", False), ("RP", True)):
        groups, decl, lid_of = {}, T.Facts(), {}
        urules, ureqs = [], []
        for lid in S:
            prem, heads, reqs, pos, rels = abstract(parts[lid], with_rel)
            key = (tuple(prem), tuple(heads), tuple(reqs), len(pos), len(rels))
            gid = groups.setdefault(key, len(groups))
            row = tuple(rels) + tuple(pos)
            decl.add(f"pd{gid}", row)
            lid_of[(gid, row)] = lid
        for key, gid in groups.items():
            prem, heads, reqs, npos, nrel = key
            dvars = tuple(f"?R{i + 1}" for i in range(nrel)) + tuple(f"?p{i + 1}" for i in range(npos))
            dp = (False, f"pd{gid}", dvars)
            if heads:
                urules.append((f"u{gid}", [dp] + list(prem), list(heads)))
            if reqs:
                ureqs.append((gid, [dp] + list(prem), list(reqs), dvars))
        same = 0; viol_same = 0; t0 = time.time(); SR.reset()
        for W, (dref, vref) in zip(worlds, ref):
            Wu = E.copy_facts(W)
            for r, s in decl.by.items():
                for xs in s:
                    Wu.add(r, xs)
            E.run(urules, Wu)
            gd = {h: set(Wu.by.get(h, ())) for h in only}
            same += gd == dref
            vv = defaultdict(set)
            for gid, prem, reqs_, dvars in ureqs:
                for b, r in viols(prem, reqs_, Wu):
                    row = tuple(b[v] for v in dvars)
                    lid = lid_of[(gid, row)]
                    vv[lid].add((tuple(b[k] for k in sorted(k for k in b if k in {v for _, _, a in parts[lid]["prem"] for v in a if E.isvar(v)} | {v for _, _, a in parts[lid]["reqs"] for v in a if E.isvar(v)})), E.ground_req(r) if False else r))
            viol_same += all(vv.get(lid, set()) == vref.get(lid, set()) for lid in vref)
        sig_S = E.sentences(urules) + sum(len(p) + len(r) for _, p, r, _ in ureqs)
        forms[name] = dict(groups=len(groups), universal_rules=len(urules), universal_requires=len(ureqs), declaration_sentences=sum(len(s) for s in decl.by.values()),
                           derived_equal_worlds=same, violations_equal_worlds=viol_same, worlds=len(worlds), steps=dict(SR.COUNT), seconds=round(time.time() - t0, 1), sigma_S=sig_S)
        print(name, forms[name], flush=True)
    out["orig_sigma_S"] = E.sentences(orig_rules) + sum(len(parts[l]["prem"]) + len(parts[l]["reqs"]) for l in S if parts[l]["reqs"])
    out["forms"] = forms
    out["laws_by_position_constants"] = {lid: sorted(a for _, _, args in parts[lid]["prem"] + parts[lid]["reqs"] + [(False, r, a) for r, a in parts[lid]["heads"]] for a in args if a in POS) for lid in S}
    dump("v4", out); print({k: v for k, v in out.items() if k != "laws_by_position_constants"})


if __name__ == "__main__":
    {"v4": cmd_v4}[sys.argv[1]]()
