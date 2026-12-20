#!/usr/bin/env python3
"""Rust 版の評価（evaluate_rs）が、Python 版（evaluate_py）と同じ意味であることを、乱数で作った小さな規則・事実で確かめる。
比べるもの: 求める文の違反の集合（法則・束縛・求める文）と、閉じたあとの文の集合。肯定・否定・個数の限定・same、頭に現れる未束縛の変数、層の違う頭を含む。
Rust 版が無い（cargo build --release をしていない）ときは、検査せず、その旨を出して 0 で終わる。"""
import copy, random, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import type_checker as tc

if not tc.RS_EVAL.exists():
    print("Rust 版がないので、検査しない（cd cscl/bootstrap/type_checker/rs_eval && cargo build --release）")
    sys.exit(0)

V = {"x", "y", "z"}
CONST = ["c0", "c1", "c2", "c3"]


def rnd_term(r, pool):
    return r.choice(pool)


def atom(r, rel, neg=False, cnt=None, pool=None):
    pool = pool or ["x", "y", "z"] + CONST
    f = {"is": rel, "from": rnd_term(r, pool)}
    if rel != "u":
        f["to"] = rnd_term(r, pool)
    if neg:
        f["neg"] = True
    if cnt is not None:
        f["at"] = {"count": cnt}
    return f


def program(seed):
    r = random.Random(seed)
    rels = ["r0", "r1", "r2", "r3"]
    rules = []
    for i in range(r.randint(1, 5)):
        head = r.randint(1, 3)
        assume = [atom(r, rels[r.randint(0, head - 1)]) for _ in range(r.randint(1, 3))]
        for _ in range(r.randint(0, 2)):
            kind = r.choice(["neg", "cnt", "same", "pos"])
            low = rels[r.randint(0, head - 1)]
            if kind == "neg":
                assume.append(atom(r, low, neg=True))
            elif kind == "cnt":
                assume.append(atom(r, low, cnt=r.choice([1, 2, {"gt": 1}, {"le": 2}, {"ge": 0}])))
            elif kind == "same":
                assume.append({"is": "same", "from": r.choice(["x", "y"]), "to": r.choice(["y", "z"] + CONST[:1]), **({"neg": True} if r.random() < .4 else {})})
            else:
                assume.append(atom(r, low))
        derive = [atom(r, rels[head])]
        require = [atom(r, rels[r.randint(0, 3)], neg=r.random() < .3) for _ in range(r.randint(0, 2))]
        rules.append((f"L{i}", {"assume": assume, "derive": derive, "require": require}))
    facts = set()
    for _ in range(r.randint(3, 25)):
        facts.add((rels[r.randint(0, 2)], (r.choice(CONST), r.choice(CONST))))
    return rules, facts


def key(v):
    lid, b, f = v
    return (lid, tuple(sorted(b.items())), repr(sorted(f.items(), key=str)) if isinstance(f, dict) else repr(f))


bad = 0
n_viol = n_new = 0
for seed in range(400):
    rules, facts = program(seed)
    F1, F2 = tc.Facts(facts), tc.Facts(facts)
    a = tc.evaluate_py(copy.deepcopy(rules), F1, V)
    b = tc.evaluate_rs(copy.deepcopy(rules), F2, V)
    sa, sb = sorted(map(key, a)), sorted(map(key, b))
    fa = {(rel, xs) for rel, s in F1.by.items() for xs in s}
    fb = {(rel, xs) for rel, s in F2.by.items() for xs in s}
    n_viol += len(a)
    n_new += len(fa) - len(facts)
    if sa != sb or fa != fb:
        bad += 1
        if bad <= 3:
            print(f"不一致 seed={seed}: 違反 py {len(sa)} / rs {len(sb)}、文 py {len(fa)} / rs {len(fb)}")
print(f"400 個の乱数の規則: 不一致 {bad}（違反の数の合計 {n_viol}、導かれた文の数の合計 {n_new}）")
sys.exit(1 if bad else 0)
