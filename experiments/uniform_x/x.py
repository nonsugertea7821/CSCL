"""体系 X: 1 つの評価・1 つの数え方・4 つの操作（README.md の定義）。前例によらず、案によらず、同じコードを使う。"""
import hashlib
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "universal_law_measure"))
import engine as E

T = E.T
isvar = E.isvar
POS = {"from", "to", "new"}      # 位置の名前（P の対象）
BUILTIN = {"same"}                # 組み込みの関係（R の対象外）

# ------------------------------------------------------------------ 計算量（評価の中の 2 つの数）
COUNT = {"scan": 0, "add": 0}
_find, _has, _add = T.Facts.find, T.Facts.has, T.Facts.add


def _count_find(self, rel, pat):
    cands = None
    for i, x in enumerate(pat):
        if x is not None:
            c = self.idx.get((rel, i, x), set())
            cands = c if cands is None or len(c) < len(cands) else cands
    pool = self.by.get(rel, ()) if cands is None else list(cands)
    COUNT["scan"] += len(pool)
    for xs in pool:
        if len(xs) == len(pat) and all(p is None or p == x for p, x in zip(pat, xs)):
            yield xs


def _count_has(self, rel, xs):
    COUNT["scan"] += 1
    return _has(self, rel, xs)


def _count_add(self, rel, xs):
    r = _add(self, rel, xs)
    if r:
        COUNT["add"] += 1
    return r


T.Facts.find, T.Facts.has, T.Facts.add = _count_find, _count_has, _count_add


def reset():
    COUNT["scan"] = COUNT["add"] = 0


def close(rules, facts):
    """X の評価。facts は (関係, 引数の並び) の並び。閉じた世界（T.Facts）を返す。"""
    W = T.Facts(list(facts))
    E.run(rules, W)
    return W


def nfacts(W):
    return sum(len(v) for v in W.by.values())


# ------------------------------------------------------------------ (1) 抽象 abs(A)
def _skeleton(rule, A):
    """規則の骨格: 変数を出現順に ?v0.. へ、A の種類の定数を穴 ('H', k) へ置き換える。戻り値: (骨格, 穴の値の並び, 穴の種類の並び)。"""
    _, prem, heads = rule
    vm, hm, vals, kinds = {}, {}, [], []

    def tv(t):
        return vm.setdefault(t, f"?v{len(vm)}")

    def rel_t(t):
        if isvar(t):
            return tv(t)
        if "R" in A and t not in BUILTIN:
            if ("r", t) not in hm:
                hm[("r", t)] = len(hm); vals.append(t); kinds.append("r")
            return ("H", hm[("r", t)])
        return t

    def arg_t(t):
        if isvar(t):
            return tv(t)
        if "P" in A and t in POS:
            if ("p", t) not in hm:
                hm[("p", t)] = len(hm); vals.append(t); kinds.append("p")
            return ("H", hm[("p", t)])
        return t

    def atom(a):
        neg, rel, args = a
        return (neg, rel_t(rel), tuple(arg_t(x) for x in args))

    sp = tuple(atom(a) for a in prem)
    sh = tuple((None,) + atom((False, r, args))[1:] for r, args in heads)
    return (sp, sh), vals, kinds


def abstract(rules, A):
    """A ⊆ {R, P}。戻り値: (新しい規則の並び, 宣言の文の並び, 群の仕様の並び)。"""
    if not A:
        return list(rules), [], []
    order, groups = [], {}
    for r in rules:
        sk, vals, kinds = _skeleton(r, A)
        key = repr(sk)
        if key not in groups:
            groups[key] = []
            order.append(key)
        groups[key].append((r, sk, vals, kinds))
    out, decl, specs = [], [], []
    for key in order:
        mem = groups[key]
        r0, sk, vals0, kinds = mem[0]
        nh = len(vals0)
        varying = [k for k in range(nh) if len({m[2][k] for m in mem}) > 1]
        if len(mem) == 1 or not varying:
            out.append(r0)
            continue
        gname = r0[0]
        vmap = {k: f"?g{j}" for j, k in enumerate(varying)}

        def fill(t):
            if isinstance(t, tuple) and len(t) == 2 and t[0] == "H":
                return vmap[t[1]] if t[1] in vmap else vals0[t[1]]
            return t

        sp, sh = sk
        prem = [(False, "d_" + gname, tuple(vmap[k] for k in varying))] + [(n, fill(rl), tuple(fill(a) for a in ar)) for n, rl, ar in sp]
        heads = [(fill(rl), tuple(fill(a) for a in ar)) for _, rl, ar in sh]
        out.append(("u_" + gname, prem, heads))
        seen = set()
        for m in mem:
            f = ("d_" + gname, tuple(m[2][k] for k in varying))
            if f not in seen:
                seen.add(f); decl.append(f)
        specs.append(dict(gname=gname, sk=sk, vals0=vals0, kinds=kinds, varying=varying, members=[m[0][0] for m in mem]))
    return out, decl, specs


# ------------------------------------------------------------------ (2) 法則を個体にする lawind(L)
def struct_facts(rules):
    facts = []
    for name, prem, heads in rules:
        vm = {}

        def cv(t):
            return vm.setdefault(t, f"${len(vm)}") if isvar(t) else t

        facts.append(("rl_n", (name, len(prem), len(heads))))
        for i, (neg, rel, args) in enumerate(prem):
            facts.append(("rl_p", (name, i, "-" if neg else "+", cv(rel)) + tuple(cv(a) for a in args)))
        for j, (rel, args) in enumerate(heads):
            facts.append(("rl_h", (name, j, cv(rel)) + tuple(cv(a) for a in args)))
    return facts


def meta_rule(sp):
    """群の骨格と同じ構造の法則から、宣言の文を導く規則（法則の上の法則）。"""
    sk, vals0, kinds, varying, gname = sp["sk"], sp["vals0"], sp["kinds"], sp["varying"], sp["gname"]
    vmap = {k: f"?g{j}" for j, k in enumerate(varying)}

    def fill(t):
        if isinstance(t, tuple) and len(t) == 2 and t[0] == "H":
            return vmap[t[1]] if t[1] in vmap else vals0[t[1]]
        if isinstance(t, str) and t.startswith("?v"):
            return "$" + t[2:]
        return t

    sp_, sh_ = sk
    prem = [(False, "rl_n", ("?l", len(sp_), len(sh_)))]
    for i, (n, rl, ar) in enumerate(sp_):
        prem.append((False, "rl_p", ("?l", i, "-" if n else "+", fill(rl)) + tuple(fill(a) for a in ar)))
    for j, (_, rl, ar) in enumerate(sh_):
        prem.append((False, "rl_h", ("?l", j, fill(rl)) + tuple(fill(a) for a in ar)))
    # 穴の値は互いに異なる（骨格が同じ = 穴の等しさの形が同じ）。組み込みの関係でも、位置の名前の外でもない。
    for a in range(len(vals0)):
        for b in range(a + 1, len(vals0)):
            if kinds[a] == kinds[b]:
                ta = vmap[a] if a in vmap else vals0[a]
                tb = vmap[b] if b in vmap else vals0[b]
                if ta != tb:
                    prem.append((True, "same", (ta, tb)))
    for k in varying:
        if kinds[k] == "r":
            for bi in BUILTIN:
                prem.append((True, "same", (vmap[k], bi)))
        else:
            prem.append((False, "pos_name", (vmap[k],)))
    head = [("d_" + gname, tuple(vmap[k] for k in varying))]
    return ("m_" + gname, prem, head)


# ------------------------------------------------------------------ (3) 事実の個体化 reify(F)
FN = ["fact_from", "fact_to"] + [f"fact_{i + 1}" for i in range(2, 16)]


def reify_rule(rule):
    name, prem, heads = rule
    out_prem, k = [], 0
    for neg, rel, args in prem:
        if rel == "same":
            out_prem.append((neg, rel, args))
        elif neg:
            out_prem.append((True, "fact_verb", (("sk", rel) + tuple(args), rel)))
        else:
            f = f"?f{k}"; k += 1
            out_prem.append((False, "fact_verb", (f, rel)))
            for i, a in enumerate(args):
                out_prem.append((False, FN[i], (f, a)))
    out_heads = []
    for rel, args in heads:
        sk = ("sk", rel) + tuple(args)
        out_heads.append(("fact_verb", (sk, rel)))
        for i, a in enumerate(args):
            out_heads.append((FN[i], (sk, a)))
    return (name, out_prem, out_heads)


def reify_facts(facts):
    out = []
    for r, xs in facts:
        sk = ("sk", r) + tuple(xs)
        out.append(("fact_verb", (sk, r)))
        for i, a in enumerate(xs):
            out.append((FN[i], (sk, a)))
    return out


def unreify(W, rel):
    return {tuple(sk[2:]) for (sk, r) in W.by.get("fact_verb", ()) if r == rel}


# ------------------------------------------------------------------ 案の構成（4 つの操作の合成）
class Prog:
    pass


def sentences(rules):
    return sum(len(p) + len(h) for _, p, h in rules)


def build(src, S):
    """案 S ⊆ {R, P, F, L} のプログラム: 規則、世界ごとに足す文の並び（宣言・構造・位置の名前）、情報。"""
    A = set(S) & {"R", "P"}
    P = Prog()
    rules1, decl, specs = abstract(src["rules0"], A)
    P.groups = len(specs)
    P.universals = len(specs)
    extra, direct_decl = [], []
    rules = list(rules1)
    if "L" in S:
        names1 = {r[0] for r in rules1}
        rules += [r for r in src["rules0"] if r[0] not in names1]
        rules += [meta_rule(sp) for sp in specs]
        extra += struct_facts(src["rules0"])
        if any("p" in sp["kinds"] for sp in specs):
            extra += [("pos_name", (p,)) for p in sorted(POS)]
            direct_decl += [("pos_name", (p,)) for p in sorted(POS)]
        P.expected_decl = decl
    else:
        extra += decl
        direct_decl += decl
        P.expected_decl = decl
    P.n_struct = sum(1 for r, _ in extra if r.startswith("rl_"))
    P.rules_plain = rules
    P.extra_plain = extra
    P.direct_plain = direct_decl
    if "F" in S:
        rules = [reify_rule(r) for r in rules]
        extra = reify_facts(extra)
        direct_decl = reify_facts(direct_decl)
    P.rules, P.extra, P.direct = rules, extra, direct_decl
    P.S = set(S)
    return P


def sigma_W(P):
    feats = set()
    if any(isvar(rl) for _, p, h in P.rules_plain for _, rl, _ in p) or any(isvar(rl) for _, p, h in P.rules_plain for rl, _ in h):
        feats.add("関係の位置の変数")
    if "F" in P.S:
        feats.add("導く側の項")
        if any(n for _, p, h in P.rules_plain for n, _, _ in p):
            feats.add("否定の前提の項")
    if "L" in P.S:
        feats.add("法則の構造の事実")
    return sorted(feats)


def program_id(P, worlds):
    h = hashlib.sha1()
    h.update(repr(P.rules).encode())
    h.update(repr(sorted(P.extra, key=repr)).encode())
    return h.hexdigest()[:12]


# ------------------------------------------------------------------ 世界の作り方（前例によらず 1 つ）
def make_worlds(base, seed=20261212, K=4):
    rng = random.Random(seed)
    base = sorted(set(base), key=repr)
    rels = sorted({r for r, _ in base})
    byrel = {r: [xs for rr, xs in base if rr == r] for r in rels}
    cols = {(r, i): sorted({xs[i] for xs in byrel[r]}, key=repr) for r in rels for i in range(len(byrel[r][0]))}
    worlds = [base]
    for _ in range(K):
        W = set(base)
        for _ in range(rng.randint(1, 5)):
            r = rng.choice(rels)
            W.add((r, tuple(rng.choice(cols[(r, i)]) for i in range(len(byrel[r][0])))))
        for _ in range(rng.randint(0, 3)):
            if W:
                W.discard(rng.choice(sorted(W, key=repr)))
        worlds.append(sorted(W, key=repr))
    return worlds


def answers(W, ans, reified):
    return {r: (unreify(W, r) if reified else set(W.by.get(r, ()))) for r in ans}
