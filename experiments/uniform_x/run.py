#!/usr/bin/env python3
"""15 通りの案 × 前例 5 つを、体系 X で等質に実行する（README.md の手順）。使い方: python3 -I run.py p1|p2|p3|p4|p5|all [--only S ...]。判定はしない。"""
import itertools
import json
import sys
import time
from pathlib import Path

import x as X
import sources as SRC

HERE = Path(__file__).resolve().parent
RES = HERE / "results"; RES.mkdir(exist_ok=True)

TERMS = "RPFL"


def subsets():
    for k in range(1, 5):
        for S in itertools.combinations(TERMS, k):
            yield "".join(S)


def sigma(P, world0_closed, reified):
    return dict(L=len(P.rules), S=X.sentences(P.rules), D=len(P.direct), W=len(X.sigma_W(P)), F=X.nfacts(world0_closed), W_items=X.sigma_W(P))


def run_prog(P, src, worlds, ref):
    """プログラム P を、世界ごとに実行する。戻り値: 同じ世界の数、計算量、世界 0 の閉じた世界。"""
    X.reset()
    same, W0, decl_ok = 0, None, None
    reified = "F" in P.S
    for k, w in enumerate(worlds):
        Wc = X.close(P.rules, (X.reify_facts(w) if reified else list(w)) + list(P.extra))
        got = X.answers(Wc, src["ans"], reified)
        same += got == ref[k]
        if k == 0:
            W0 = Wc
            if "L" in P.S and P.expected_decl is not None and any(r.startswith("rl_") for r, _ in P.extra_plain):
                names = {r for r, _ in P.expected_decl}
                if names:
                    derived = {(r, xs) for r in names for xs in (X.unreify(Wc, r) if reified else Wc.by.get(r, ()))}
                    decl_ok = derived == set(P.expected_decl)
    return same, dict(X.COUNT), W0, decl_ok


def cmd(name, only=None):
    t0 = time.time()
    src = SRC.SOURCES[name]()
    worlds = X.make_worlds(src["base"])
    # 元（ソース）: 世界ごとの答えと、計算量
    P0 = X.build(src, set())
    X.reset()
    ref, W0 = [], None
    for k, w in enumerate(worlds):
        Wc = X.close(src["rules0"], list(w))
        ref.append(X.answers(Wc, src["ans"], False))
        if k == 0:
            W0 = Wc
    base_cost = dict(X.COUNT)
    out = dict(precedent=name, rules0=len(src["rules0"]), worlds=len(worlds), base_sentences=len(worlds[0]), answers=len(src["ans"]),
               answer_sentences=sum(len(v) for v in ref[0].values()),
               worlds_differ_from_world0=sum(1 for r in ref if r != ref[0]),
               source=dict(sigma=sigma(P0, W0, False), steps=base_cost, same_worlds=len(worlds)), cells={})
    print(name, {k: v for k, v in out.items() if k != "cells"}, flush=True)
    cache = {}
    for key in subsets():
        if only and key not in only:
            continue
        S = set(key)
        P = X.build(src, S)
        pid = X.program_id(P, worlds)
        if pid in cache:
            res = dict(cache[pid]); res["same_program_as"] = cache[pid]["key"]
        else:
            t1 = time.time()
            same, steps, Wc, decl_ok = run_prog(P, src, worlds, ref)
            res = dict(key=key, program=pid, same_worlds=same, worlds=len(worlds), steps=steps, sigma=sigma(P, Wc, "F" in S),
                       groups=P.groups, struct_facts=P.n_struct, decl_derived_equal=decl_ok, seconds=round(time.time() - t1, 1))
            cache[pid] = res
        res["key"] = key
        out["cells"][key] = res
        print(name, key, {k: v for k, v in res.items() if k != "sigma"}, res["sigma"], flush=True)
        (RES / f"cells_{name}.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str), encoding="utf-8")
    out["seconds"] = round(time.time() - t0, 1)
    (RES / f"cells_{name}.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str), encoding="utf-8")


if __name__ == "__main__":
    which = sys.argv[1]
    only = sys.argv[3:] if len(sys.argv) > 2 and sys.argv[2] == "--only" else None
    for n in (["P1", "P2", "P3", "P4", "P5"] if which == "all" else [which.upper()]):
        cmd(n, only)
