"""L のメタ規則の類似性の測定（README.md の手順）。`python3 sim.py`。"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "uniform_x"))
import x as X
import sources as S
from x import isvar

FN = X.FN


def uses(rules, extra=(), data=None):
    """`exp/f-only` の `fonly.py` の `uses` と同じ（README の c_R・c_H・c_S・c_N・c_L）。"""
    c = set()
    for _, p, h in rules:
        for n, rl, ar in p:
            if isvar(rl):
                c.add("c_R")
            if n and any(isinstance(a, tuple) for a in ar):
                c.add("c_N")
            if rl in ("fact_verb",) or rl in FN:
                c.add("c_S")
        for rl, ar in h:
            if isvar(rl):
                c.add("c_R")
            if any(isinstance(a, tuple) for a in ar):
                c.add("c_H")
            if rl in ("fact_verb",) or rl in FN:
                c.add("c_S")
    if any(r.startswith("law_") for r, _ in extra):
        c.add("c_L")
    if data in ("ided", "reified"):
        c.add("c_S")
    return c


def shape(rule):
    _, p, h = rule
    return dict(prem=len(p), head=len(h), neg_same=sum(1 for n, r, _ in p if n and r == "same"),
                relvar=sum(1 for _, r, _ in p if isvar(r)) + sum(1 for r, _ in h if isvar(r)))


def dist(rules):
    ss = [shape(r) for r in rules]
    if not ss:
        return {}
    out = {}
    for k in ("prem", "head", "neg_same", "relvar"):
        v = [s[k] for s in ss]
        out[k] = dict(min=min(v), max=max(v), sum=sum(v))
    return out


def skel(r, A):
    return repr(X._skeleton(r, A)[0])


def compress(rules, A):
    out, decl, specs = X.abstract(rules, A)
    return dict(groups=len(specs), members=sum(len(sp["members"]) for sp in specs), rules_after=len(out), rules_before=len(rules))


def cell(src, A):
    rules0 = src["rules0"]
    rules1, decl, specs = X.abstract(rules0, A)
    metas = [X.meta_rule(sp) for sp in specs]
    us = [r for r in rules1 if r[0].startswith("u_")]
    AA = {"R", "P"}
    pairs = [(m[0], u[0]) for m in metas for u in us if skel(m, AA) == skel(u, AA)]
    extra = X.struct_facts(rules0)
    return dict(
        A=sorted(A), groups=len(specs), members=sum(len(sp["members"]) for sp in specs),
        n_meta=len(metas), n_u=len(us), n_rules0=len(rules0),
        q2_meta=dist(metas), q2_u=dist(us), q2_rules0=dist(rules0),
        q3_pairs=len(metas) * len(us), q3_match=len(pairs), q3_match_list=pairs,
        q3_distinct_meta_skel=len({skel(m, AA) for m in metas}), q3_distinct_u_skel=len({skel(u, AA) for u in us}),
        q4_meta=compress(metas, AA), q4_u=compress(us, AA), q4_rules0=compress(rules0, AA),
        q5_meta=sorted(uses(metas, extra)), q5_u=sorted(uses(us)), q5_rules0=sorted(uses(rules0)),
        n_struct=len(extra),
    )


def laws_as_facts():
    TT, O, V, laws, F0 = S.lib()
    rels = {r: len(v) for r, v in F0.by.items()}
    hit = {r: n for r, n in rels.items() if any(k in r for k in ("law", "prem", "deriv", "assum"))}
    return dict(laws=len(laws), relations_total=len(rels), related_relations=hit)


def main():
    srcs = {"P1": S.src_p1, "P2": S.src_p2, "P3": S.src_p3, "P4": S.src_p4, "P5": S.src_p5}
    out = {"cells": {}, "laws_as_facts": laws_as_facts()}
    for name, f in srcs.items():
        src = f()
        for A in ({"R"}, {"P"}, {"R", "P"}):
            out["cells"][f"{name}|{'+'.join(sorted(A))}"] = cell(src, A)
            c = out["cells"][f"{name}|{'+'.join(sorted(A))}"]
            print(name, sorted(A), "groups", c["groups"], "meta", c["n_meta"], "match", c["q3_match"], "/", c["q3_pairs"], flush=True)
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "cells.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=list), encoding="utf-8")


if __name__ == "__main__":
    main()
