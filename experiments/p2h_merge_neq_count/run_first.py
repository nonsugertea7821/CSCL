import itertools, json, random, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
CLASSES = {"pos": (0, 0, 0), "pos+neg": (1, 0, 0), "pos+neq": (0, 1, 0), "pos+cnt": (0, 0, 1), "all": (1, 1, 1)}


def partitions(elems):
    if not elems: yield []; return
    first, rest = elems[0], elems[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def cntle(rel, x, elems, n):
    return sum(1 for y in elems if (x, y) in rel) <= n


def lvl(rules, facts, elems, nrel):
    """層 = 関係の添字。層ごとに、頭の関係がその層の規則を、増えなくなるまで当てる。"""
    M = {r: {(a, b) for (rr, a, b) in facts if rr == r} for r in range(nrel)}
    for k in range(nrel):
        changed = True
        while changed:
            changed = False
            for body, head in rules:
                if head[0] != k: continue
                for v in itertools.product(elems, repeat=3):
                    ok = True
                    for lit in body:
                        t = lit[0]
                        if t == "pos": ok = (v[lit[2]], v[lit[3]]) in M[lit[1]]
                        elif t == "neg": ok = (v[lit[2]], v[lit[3]]) not in M[lit[1]]
                        elif t == "neq": ok = v[lit[1]] != v[lit[2]]
                        elif t == "cnt": ok = cntle(M[lit[1]], v[lit[2]], elems, lit[3])
                        if not ok: break
                    if ok:
                        h = (v[head[1]], v[head[2]])
                        if h not in M[k]: M[k].add(h); changed = True
    return M


def gen(rng, cls):
    neg, neq, cnt = CLASSES[cls]
    nrel = rng.randint(2, 3)
    nel = rng.randint(2, 3)
    rules = []
    for _ in range(rng.randint(1, 2)):
        head_rel = rng.randint(1, nrel - 1)
        body = [("pos", rng.randint(0, head_rel), rng.randint(0, 2), rng.randint(0, 2)) for _ in range(rng.randint(1, 2))]
        # pos の関係は頭の層以下
        if neg: body.append(("neg", rng.randint(0, head_rel - 1), rng.randint(0, 2), rng.randint(0, 2)))
        if neq: body.append(("neq", rng.randint(0, 2), rng.randint(0, 2)))
        if cnt: body.append(("cnt", rng.randint(0, head_rel - 1), rng.randint(0, 2), rng.randint(0, 2)))
        rules.append((body, (head_rel, rng.randint(0, 2), rng.randint(0, 2))))
    facts = {(rng.randint(0, nrel - 1), rng.randint(0, nel - 1), rng.randint(0, nel - 1)) for _ in range(rng.randint(0, 5))}
    return nrel, list(range(nel)), rules, facts


def check(nrel, elems, rules, facts):
    out = []
    M = lvl(rules, facts, elems, nrel)
    for part in partitions(elems):
        cls = {e: i for i, p in enumerate(part) for e in p}
        subst = all(((x, y) in M[r]) <= ((x2, y2) in M[r]) for r in range(nrel) for x in elems for y in elems
                    for x2 in elems for y2 in elems if cls[x] == cls[x2] and cls[y] == cls[y2])
        if not subst: continue
        qelems = list(range(len(part)))
        qfacts = {(r, cls[a], cls[b]) for (r, a, b) in facts}
        Q = lvl(rules, qfacts, qelems, nrel)
        QM = {r: {(cls[a], cls[b]) for (a, b) in M[r]} for r in range(nrel)}
        out.append((part, Q == QM, {r: sorted(Q[r] ^ QM[r]) for r in range(nrel) if Q[r] != QM[r]}))
    return out


res = {}
for cls in CLASSES:
    rng = random.Random(0)
    worlds = checks = bad = nt = nt_bad = 0
    ex = []
    for i in range(N):
        nrel, elems, rules, facts = gen(rng, cls)
        worlds += 1
        for part, ok, diff in check(nrel, elems, rules, facts):
            checks += 1
            trivial = all(len(p) == 1 for p in part)
            nt += (not trivial)
            if not ok and not trivial: nt_bad += 1
            if not ok:
                bad += 1
                if len(ex) < 3: ex.append({"world": i, "rules": rules, "facts": sorted(facts), "elems": elems, "merge": part, "diff": {str(k): v for k, v in diff.items()}})
    res[cls] = {"worlds": worlds, "subst_cases": checks, "mismatch": bad, "nontrivial_cases": nt, "nontrivial_mismatch": nt_bad, "examples": ex}
    print(cls, worlds, checks, bad, nt, nt_bad, flush=True)
json.dump(res, open("results/summary.json", "w"), ensure_ascii=False, indent=1)
