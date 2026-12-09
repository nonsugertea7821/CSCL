"""実験K: 法則 213件を一階の文として読み、M での違反を、same の読みと領域の組み合わせごとに数える。
使い方: python eval_modes.py <world.json> <出力する json>
読み: checker（型検査器の評価。実験I の I3 の再現用）／identity（恒等）／relation（M の same の表）
領域: A（すべての要素）／E（exists の文を持つ要素）"""
import collections
import json
import sys

W = json.load(open(sys.argv[1]))
rels = W["rels"]
SAME, EXISTS = rels.index("same"), rels.index("exists")
M = W["py"]
tab = collections.defaultdict(set)
for f in M:
    tab[f[0]].add(tuple(f[1:]))
ALL = sorted({x for f in M for x in f[1:]} | set(range(len(W["elems"]))))
E = {t[0] for t in tab[EXISTS]}
idx = {}


def lookup(r, cols, vals):
    """表 r の、列 cols が vals に一致する行。"""
    key = (r, cols)
    if key not in idx:
        d = collections.defaultdict(list)
        for row in tab[r]:
            d[tuple(row[c] for c in cols)].append(row)
        idx[key] = d
    return idx[key].get(tuple(vals), [])


def run_rule(r, smode, dom):
    D = ALL if dom == "A" else sorted(E)
    Dset = set(D)
    inD = (lambda v: True) if dom == "A" else (lambda v: v in Dset)
    pos = [a for a in r["assume"] if a["n"] == 0 and a["c"] is None]
    neg = [a for a in r["assume"] if a["n"] == 1 and a["c"] is None]
    cnt = [a for a in r["assume"] if a["c"] is not None]
    heads = [("derive", a) for a in r["derive"]] + [("require", a) for a in r["require"]]
    stats = {"bind": 0, "viol": 0}

    def val(x, env):
        return x if x >= 0 else env.get(x)

    def sameq(a, env, sign):
        """same の原子 a（符号 sign: 肯定 True／否定 False）の真偽。束縛されない変数は None を返す。"""
        x, y = (val(t, env) for t in a["a"])
        return x, y

    def holds_atom(a, env, existential_free=True):
        """原子 a が、env の下で M で成り立つか。束縛されない変数は、領域 D を動く存在量化。"""
        r_ = a["r"]
        if r_ == SAME and smode != "relation":
            x, y = (val(t, env) for t in a["a"])
            if x is not None and y is not None:
                return x == y
            if x is None and y is None:
                return len(D) > 0
            v = x if x is not None else y
            return inD(v)
        cols = tuple(i for i, t in enumerate(a["a"]) if val(t, env) is not None)
        vs = [val(a["a"][i], env) for i in cols]
        for row in lookup(r_, cols, vs):
            ok, e2 = True, {}
            for i, t in enumerate(a["a"]):
                if i in cols:
                    continue
                if not inD(row[i]) or (t in e2 and e2[t] != row[i]):
                    ok = False
                    break
                e2[t] = row[i]
            if ok:
                return True
        return False

    def count_atom(a, env):
        cols = tuple(i for i, t in enumerate(a["a"]) if val(t, env) is not None)
        vs = [val(a["a"][i], env) for i in cols]
        rows = lookup(a["r"], cols, vs)
        return sum(1 for row in rows if all(inD(row[i]) for i in range(len(row)) if i not in cols))

    def neg_ok(a, env):
        if a["r"] == SAME and smode == "checker":
            x, y = (val(t, env) for t in a["a"])
            return True if x is None or y is None else x != y
        return not holds_atom(a, env)

    def cnt_ok(a, env):
        op, k = a["c"]
        n = count_atom(a, env)
        return {"eq": n == k, "gt": n > k, "ge": n >= k, "lt": n < k, "le": n <= k}.get(op, True)

    def body_ok(env):
        return all(neg_ok(a, env) for a in neg) and all(cnt_ok(a, env) for a in cnt)

    def join(todo, env):
        """肯定の原子を、束縛の多いものから順に結合する。"""
        if not todo:
            yield env
            return
        # 束縛が最も多い原子を選ぶ
        best = max(range(len(todo)), key=lambda i: sum(1 for t in todo[i]["a"] if val(t, env) is not None))
        a, rest = todo[best], todo[:best] + todo[best + 1:]
        if a["r"] == SAME and smode != "relation":
            x, y = (val(t, env) for t in a["a"])
            if smode == "checker":
                if x is not None and y is not None:
                    if x == y:
                        yield from join(rest, env)
                elif x is not None or y is not None:
                    v = x if x is not None else y
                    t = a["a"][1] if x is not None else a["a"][0]
                    yield from join(rest, {**env, t: v})
                return
            # identity
            if x is not None and y is not None:
                if x == y and inD(x):
                    yield from join(rest, env)
            elif x is not None or y is not None:
                v = x if x is not None else y
                t = a["a"][1] if x is not None else a["a"][0]
                if inD(v):
                    yield from join(rest, {**env, t: v})
            else:
                for v in D:
                    yield from join(rest, {**env, a["a"][0]: v, a["a"][1]: v})
            return
        cols = tuple(i for i, t in enumerate(a["a"]) if val(t, env) is not None)
        vs = [val(a["a"][i], env) for i in cols]
        for row in lookup(a["r"], cols, vs):
            e2, ok = dict(env), True
            for i, t in enumerate(a["a"]):
                if i in cols:
                    continue
                if not inD(row[i]) or (t in e2 and e2[t] != row[i]):
                    ok = False
                    break
                e2[t] = row[i]
            if ok:
                yield from join(rest, e2)

    needed = {t for _, a in heads for t in a["a"] if t < 0}

    def fill(env, vars_):
        if not vars_:
            yield env
            return
        v, rest = vars_[0], vars_[1:]
        for d in D:
            yield from fill({**env, v: d}, rest)

    for env in join(pos, {}):
        if not body_ok(env):
            continue
        # 導く文・求める文だけに現れる束縛されない変数は、導く文では全称（領域を動く）、求める文では存在量化
        free_d = sorted(t for k, a in heads if k == "derive" for t in a["a"] if t < 0 and t not in env)
        free_d = sorted(set(free_d))
        for env2 in fill(env, free_d):
            stats["bind"] += 1
            for kind, a in heads:
                if kind == "derive":
                    if a["r"] == SAME and smode == "identity":
                        x, y = (val(t, env2) for t in a["a"])
                        ok = (x == y)
                    elif a["r"] == SAME:      # checker／relation: 導かれる関係 same の表への所属
                        ok = (val(a["a"][0], env2), val(a["a"][1], env2)) in tab[SAME]
                    else:
                        ok = holds_atom(a, env2)
                    stats["viol"] += (0 if ok else 1)
                else:
                    if a["r"] == SAME and smode == "checker":
                        x, y = (val(t, env2) for t in a["a"])
                        h = (x == y) if x is not None and y is not None else None
                        if a["n"] == 0:
                            bad = (h is None) or (not h)
                        else:
                            bad = (h is not None) and h
                    elif a["c"] is not None:
                        bad = not cnt_ok(a, env2)
                    else:
                        h = holds_atom(a, env2)
                        bad = (not h) if a["n"] == 0 else h
                    stats["viol"] += 1 if bad else 0
    return stats


out = {}
for smode in ("checker", "identity", "relation"):
    for dom in ("A", "E"):
        if smode == "checker" and dom == "E":
            continue
        res = {}
        for r in W["rules"]:
            if any(a["r"] == SAME for k in ("assume", "derive", "require") for a in r[k]) or (smode == "checker" and r["require"]):
                res[r["id"]] = run_rule(r, smode, dom)
        out[f"{smode}/{dom}"] = res
        v = {k: s["viol"] for k, s in res.items() if s["viol"]}
        print(f"{smode}/{dom}: 法則{len(res)}件を評価。違反を持つ法則 {len(v)} 件、違反の総数 {sum(v.values())}: {v}", flush=True)
json.dump(out, open(sys.argv[2], "w"), ensure_ascii=False, indent=1)
