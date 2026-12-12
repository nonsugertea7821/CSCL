#!/usr/bin/env python3
"""F にしか言えないことの定義と、F の計算量の由来（README.md の手順）。使い方: python3 fonly.py cost|say [前例...]。判定はしない。"""
import json
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "uniform_x"))
import x as X
import sources as SRC

E, T, isvar = X.E, X.T, X.isvar
RES = HERE / "results"; RES.mkdir(exist_ok=True)
FN = X.FN


def dump(name, obj):
    (RES / f"{name}.json").write_text(json.dumps(obj, ensure_ascii=False, indent=1, default=str), encoding="utf-8")


# ------------------------------------------------------------------ 事実の個体化の 3 つの形（前提の並び・束縛済みの文の照合）
def reify_variant(rule, mode):
    """mode 0: 体系 X の並び。1: 束縛済みの引数を持つ前提を先にする。2: 引数がすべて束縛済みの肯定の前提を、項 1 つで照合する。"""
    name, prem, heads = rule
    bound, out, k = set(), [], 0

    def is_bound(a):
        return (not isvar(a)) or a in bound

    for neg, rel, args in prem:
        if rel == "same":
            out.append((neg, rel, args)); continue
        if neg:
            out.append((True, "fact_verb", (("sk", rel) + tuple(args), rel))); continue
        all_bound = is_bound(rel) and all(is_bound(a) for a in args)
        if mode == 3 and not isvar(rel):
            f = f"?f{k}"; k += 1
            parts = [(False, f"fact_verb@{rel}", (f,))] + [(False, f"{FN[i]}@{rel}", (f, a)) for i, a in enumerate(args)]
            first = [p for p in parts[1:] if is_bound(p[2][1])]
            parts = first + [p for p in parts if p not in first]
            out += parts
        elif mode == 2 and all_bound:
            out.append((False, "fact_verb", (("sk", rel) + tuple(args), rel)))
        else:
            f = f"?f{k}"; k += 1
            parts = [(False, "fact_verb", (f, rel))] + [(False, FN[i], (f, a)) for i, a in enumerate(args)]
            if mode >= 1:
                first = [p for p in parts[1:] if is_bound(p[2][1])]
                rest = [p for p in parts if p not in first]
                parts = first + rest
            out += parts
        for a in (rel,) + tuple(args):
            if isvar(a):
                bound.add(a)
    out_heads = []
    for rel, args in heads:
        sk = ("sk", rel) + tuple(args)
        out_heads.append(("fact_verb", (sk, rel)))
        for i, a in enumerate(args):
            out_heads.append((FN[i], (sk, a)))
        if mode == 3 and not isvar(rel):
            out_heads.append((f"fact_verb@{rel}", (sk,)))
            for i, a in enumerate(args):
                out_heads.append((f"{FN[i]}@{rel}", (sk, a)))
    return (name, out, out_heads)


def reify_facts3(facts):
    out = X.reify_facts(facts)
    for r, xs in facts:
        sk = ("sk", r) + tuple(xs)
        out.append((f"fact_verb@{r}", (sk,)))
        for i, a in enumerate(xs):
            out.append((f"{FN[i]}@{r}", (sk, a)))
    return out


# ------------------------------------------------------------------ 前提ごとの候補の数を数える評価（体系 X の評価と同じ規則で、数を前提ごとに分ける）
def match_t(prem, i, F, b, name, tr):
    if i == len(prem):
        yield b
        return
    neg, rel, args = prem[i]
    if neg:
        before = X.COUNT["scan"]
        ok = not E.holds(F, E.ground(rel, b), tuple(E.ground(a, b) for a in args))
        tr[("¬" + str(rel if not isvar(rel) else "?"))] += X.COUNT["scan"] - before
        if ok:
            yield from match_t(prem, i + 1, F, b, name, tr)
        return
    rels = [E.ground(rel, b)] if (not isvar(rel) or rel in b) else list(F.by)
    for r in rels:
        pat = tuple((E.ground(a, b) if (not isvar(a) or a in b) else None) for a in args)
        before = X.COUNT["scan"]
        cands = list(F.find(r, pat))
        tr[str(r)] += X.COUNT["scan"] - before
        for xs in cands:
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
                yield from match_t(prem, i + 1, F, nb, name, tr)


def run_traced(rules, F, tr):
    rs = [(n, E.order(p), h) for n, p, h in rules]
    while True:
        new = set()
        for name, prem, heads in rs:
            for b in match_t(prem, 0, F, {}, name, tr):
                for rel, args in heads:
                    new.add((E.ground(rel, b), tuple(E.ground(a, b) for a in args)))
        added = [(r, xs) for r, xs in new if not F.has(r, xs)]
        if not added:
            return
        for r, xs in added:
            F.add(r, xs)


# ------------------------------------------------------------------ 計算量
def cmd_cost(precedents):
    out = {}
    for name in precedents:
        src = SRC.SOURCES[name]()
        worlds = X.make_worlds(src["base"])
        res = dict(rules0=len(src["rules0"]), worlds=len(worlds))
        X.reset()
        ref = []
        for w in worlds:
            ref.append(X.answers(X.close(src["rules0"], list(w)), src["ans"], False))
        res["source"] = dict(X.COUNT)
        for key in ("F", "RF"):
            P = X.build(src, set(key))
            rules_plain, extra_plain = P.rules_plain, P.extra_plain
            cell = {}
            for mode in (0, 1, 2, 3):
                rules = [reify_variant(r, mode) for r in rules_plain]
                X.reset(); same = 0; t0 = time.time()
                for w, r0 in zip(worlds, ref):
                    Wc = X.close(rules, (reify_facts3 if mode == 3 else X.reify_facts)(list(w) + list(extra_plain)))
                    same += X.answers(Wc, src["ans"], True) == r0
                cell[f"mode{mode}"] = dict(steps=dict(X.COUNT), same_worlds=same, seconds=round(time.time() - t0, 1),
                                           ratio_scan=round(X.COUNT["scan"] / res["source"]["scan"], 2), ratio_add=round(X.COUNT["add"] / res["source"]["add"], 2))
                print(name, key, mode, cell[f"mode{mode}"], flush=True)
            # (a) 前提ごとの候補の数（世界 0、体系 X の並び）
            tr = Counter(); X.reset()
            rules = [reify_variant(r, 0) for r in rules_plain]
            W = T.Facts(X.reify_facts(list(worlds[0]) + list(extra_plain)))
            if name != "P5":     # P5 は、世界 0 の 1 回の評価に約 100 秒かかるが、同じ手順で数える
                pass
            run_traced(rules, W, tr)
            cell["per_premise_scan_world0"] = dict(tr.most_common(12))
            cell["per_premise_total"] = sum(tr.values())
            res[key] = cell
            print(name, key, "per premise:", dict(tr.most_common(6)), flush=True)
        out[name] = res
        dump(f"cost_{name}", res)
    return out


# ------------------------------------------------------------------ 主張（README の T1〜T5）
def uses(rules, extra=(), data=None):
    """規則の集まりと世界が使う能力（README の c_R・c_H・c_S・c_N・c_L）。data: 世界での文の個体化（"ided": 文の識別子つき、"reified": 引数の数によらない全文の形）。"""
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


# 15 案の能力（README）
CAP = {"R": {"c_R"}, "P": set(), "F": {"c_H", "c_S", "c_N", "c_R"}, "L": {"c_L"}}



def cases():
    out = []
    for m in range(1, 16):
        name = [x for i, x in enumerate("RPFL") if m >> i & 1]
        caps = set()
        for x in name:
            caps |= CAP[x]
        out.append(("{" + ", ".join(name) + "}", caps))
    return out


def vars_in_order(atoms):
    seen = []
    for neg, rel, args in atoms:
        if neg:
            continue
        for a in (rel,) + tuple(args):
            if isvar(a) and a not in seen:
                seen.append(a)
    return seen


def sk_dec(sk):
    return (sk[1], tuple(sk[2:]))


# ---- T1・T2: P5 の導出の記録
def t1_reference(rules0, W):
    rec = set()
    for name, prem, heads in rules0:
        for b in E.match(E.order(prem), 0, W, {}):
            ps = tuple((E.ground(rl, b), tuple(E.ground(a, b) for a in ar)) for n, rl, ar in prem if not n and rl != "same")
            for rl, ar in heads:
                rec.add((name, (E.ground(rl, b), tuple(E.ground(a, b) for a in ar)), ps))
    return rec


def t1_writings(rules0):
    vs = {n: vars_in_order(p) for n, p, h in rules0}
    byname = {n: (p, h) for n, p, h in rules0}
    W = {}
    # T1a: 法則ごとの証拠の関係（導く文の引数でなく、法則の変数のすべて）
    W["T1a"] = dict(label="法則ごとの証拠の関係 rec__法則(変数…)", data=None, extra=[],
                    rules=[(f"w_{n}", [p for p in prem], [("rec__" + n, tuple(vs[n]))]) for n, prem, h in rules0])
    def dec_a(Wd):
        out = set()
        for n, (p, h) in byname.items():
            for vals in Wd.by.get("rec__" + n, ()):
                b = dict(zip(vs[n], vals))
                ps = tuple((E.ground(rl, b), tuple(E.ground(a, b) for a in ar)) for ng, rl, ar in p if not ng and rl != "same")
                for rl, ar in h:
                    out.add((n, (E.ground(rl, b), tuple(E.ground(a, b) for a in ar)), ps))
        return out
    W["T1a"]["decode"] = dec_a
    # T1b: 文を個体にした 1 つの関係 deriv / dprem（導く側の項 sk）
    rb = []
    for n, prem, heads in rules0:
        inst = ("inst", n) + tuple(vs[n])
        hs = [("deriv", (inst, ("sk", rl) + tuple(ar))) for rl, ar in heads]
        k = 0
        for ng, rl, ar in prem:
            if not ng and rl != "same":
                hs.append(("dprem", (inst, k, ("sk", rl) + tuple(ar)))); k += 1
        rb.append((f"wb_{n}", prem, hs))
    def dec_b(Wd):
        by = {}
        for inst, h in Wd.by.get("deriv", ()):
            by.setdefault(inst, [h, {}])
        for inst, i, p in Wd.by.get("dprem", ()):
            by[inst][1][i] = p
        return {(inst[1], sk_dec(h), tuple(sk_dec(ps[i]) for i in sorted(ps))) for inst, (h, ps) in by.items()}
    W["T1b"] = dict(label="導出の記録を文の個体の関係にする deriv(inst, sk(導く文)), dprem(inst, i, sk(前提))", data=None, extra=[], rules=rb, decode=dec_b)
    # T1c: 法則の構造の事実 + 形ごとの 1 本の法則。形（incl・comp）に当てはまらない法則は、T1b の書き方で足す
    extra, rest, ninc, ncomp = [], [], 0, 0
    for n, prem, heads in rules0:
        pr = [p for p in prem]
        if (len(pr) == 1 and not pr[0][0] and len(heads) == 1 and not isvar(pr[0][1]) and not isvar(heads[0][0])
                and len(pr[0][2]) == 2 and pr[0][2] == heads[0][1] and len(set(pr[0][2])) == 2):
            extra.append(("law_incl", (n, pr[0][1], heads[0][0]))); ninc += 1
        elif (len(pr) == 2 and not pr[0][0] and not pr[1][0] and len(heads) == 1 and all(len(p[2]) == 2 for p in pr)
              and not isvar(pr[0][1]) and not isvar(pr[1][1]) and not isvar(heads[0][0])
              and pr[0][2][1] == pr[1][2][0] and heads[0][1] == (pr[0][2][0], pr[1][2][1]) and len({pr[0][2][0], pr[0][2][1], pr[1][2][1]}) == 3):
            extra.append(("law_comp", (n, pr[0][1], pr[1][1], heads[0][0]))); ncomp += 1
        else:
            rest.append(n)
    rc = [("m_incl", [(False, "law_incl", ("?l", "?p", "?h")), (False, "?p", ("?x", "?y"))],
           [("deriv", (("inst", "?l", "?x", "?y"), ("sk", "?h", "?x", "?y"))), ("dprem", (("inst", "?l", "?x", "?y"), 0, ("sk", "?p", "?x", "?y")))]),
          ("m_comp", [(False, "law_comp", ("?l", "?p", "?q", "?h")), (False, "?p", ("?x", "?y")), (False, "?q", ("?y", "?z"))],
           [("deriv", (("inst", "?l", "?x", "?y", "?z"), ("sk", "?h", "?x", "?z"))),
            ("dprem", (("inst", "?l", "?x", "?y", "?z"), 0, ("sk", "?p", "?x", "?y"))),
            ("dprem", (("inst", "?l", "?x", "?y", "?z"), 1, ("sk", "?q", "?y", "?z")))])]
    rc += [r for r in rb if r[0][3:] in rest]
    def dec_c(Wd):
        by = {}
        for inst, h in Wd.by.get("deriv", ()):
            by.setdefault(inst, [h, {}])
        for inst, i, p in Wd.by.get("dprem", ()):
            by[inst][1][i] = p
        return {(inst[1], sk_dec(h), tuple(sk_dec(ps[i]) for i in sorted(ps))) for inst, (h, ps) in by.items()}
    W["T1c"] = dict(label=f"法則の構造の事実 law_incl/law_comp + 形ごとの 1 本の法則（形に当てはまる法則 incl {ninc}・comp {ncomp}、残り {len(rest)} 本は T1b の形）",
                    data=None, extra=extra, rules=rc, decode=dec_c, covered=ninc + ncomp, rest=len(rest))
    return W


def t2_writings(rules0):
    vs = {n: vars_in_order(p) for n, p, h in rules0}
    W = {}
    W["T2a"] = dict(label="法則ごとの関係 by__法則(導く文の引数)", data=None, extra=[],
                    rules=[(f"w_{n}", prem, [("by__" + n, tuple(a)) for rl, a in heads]) for n, prem, heads in rules0],
                    decode=lambda Wd: {(rl, tuple(x)) if False else (n2, (hr, tuple(x))) for n2, hr in [(n, h[0][0]) for n, p, h in rules0] for x in Wd.by.get("by__" + n2, ())})
    W["T2b"] = dict(label="文の個体への 1 つの関係 derived_by(sk(導く文), 法則)", data=None, extra=[],
                    rules=[(f"w_{n}", prem, [("derived_by", (("sk", rl) + tuple(a), n)) for rl, a in heads]) for n, prem, heads in rules0],
                    decode=lambda Wd: {(n, sk_dec(sk)) for sk, n in Wd.by.get("derived_by", ())})
    return W


def run_write(wr, base_facts, rules0):
    """元の法則（導出そのもの）に、記録の層の規則を足して評価する。記録の層の規則・能力だけを数える。"""
    X.reset()
    Wd = X.close(list(rules0) + wr["rules"], list(base_facts) + list(wr["extra"]))
    return Wd, dict(X.COUNT)


# ---- T3: 全文への主張（引数の数によらない 1 本の法則）
def t3_writings(base):
    rels = sorted({r for r, _ in base})
    ar = sorted({len(x) for _, x in base})
    W = {}
    names = {r: "stated__" + str(r) for r in rels}
    W["T3a"] = dict(label="関係ごとの法則 stated__関係(引数…)", data=None, extra=[], world=base,
                    rules=[(f"s_{r}", [(False, r, tuple(f"?x{i}" for i in range(len(next(x for rr, x in base if rr == r)))))], [(names[r], tuple(f"?x{i}" for i in range(len(next(x for rr, x in base if rr == r)))))]) for r in rels],
                    decode=lambda Wd: {(r, tuple(x)) for r in rels for x in Wd.by.get(names[r], ())})
    W["T3b"] = dict(label="関係の位置の変数 + 引数の数ごとの法則 stated_k(?r, 引数…)", data=None, extra=[], world=base,
                    rules=[(f"s_{k}", [(False, "?r", tuple(f"?x{i}" for i in range(k)))], [(f"stated_{k}", ("?r",) + tuple(f"?x{i}" for i in range(k)))]) for k in ar],
                    decode=lambda Wd: {(x[0], tuple(x[1:])) for k in ar for x in Wd.by.get(f"stated_{k}", ())})
    W["T3c"] = dict(label="関係の位置の変数 + 導く側の項 + 引数の数ごとの法則 stated(sk(?r, 引数…))（?r が stated 自身を動いて無限に入れ子の個体を作るので、¬same(?r, stated) を足した）", data=None, extra=[], world=base,
                    rules=[(f"s_{k}", [(False, "?r", tuple(f"?x{i}" for i in range(k))), (True, "same", ("?r", "stated"))], [("stated", (("sk", "?r") + tuple(f"?x{i}" for i in range(k)),))]) for k in ar],
                    decode=lambda Wd: {sk_dec(x[0]) for x in Wd.by.get("stated", ())})
    W["T3d"] = dict(label="文が個体の世界（fact_verb(f, 関係) …）+ 1 本の法則 stated(?f)", data="reified", extra=[], world=X.reify_facts(base),
                    rules=[("s_all", [(False, "fact_verb", ("?f", "?r"))], [("stated", ("?f",))])],
                    decode=lambda Wd: {sk_dec(x[0]) for x in Wd.by.get("stated", ())})
    return W, ar


# ---- T4: 入れ子の文
def t4_world(maxd):
    parent = [("a", "b"), ("b", "c"), ("c", "d")]
    C = {("parent", p) for p in parent}
    C |= {("anc", p) for p in parent} | {("anc", ("a", "c")), ("anc", ("b", "d")), ("anc", ("a", "d"))}
    cands = [("parent", ("a", "b")), ("anc", ("a", "d")), ("anc", ("d", "a")), ("parent", ("a", "c")), ("anc", ("b", "c"))]
    spk = ["s1", "s2", "s3", "s4", "s5"]
    items = []
    for d in range(1, maxd + 1):
        for ch in (tuple(spk[:d]), tuple(reversed(spk[:d]))):
            for r, x in cands:
                items.append((ch, r, x))
    ref = {(ch, r, x) for ch, r, x in items if (r, x) in C}
    return C, items, ref


def t4_writings(C, items, dr):
    rels = sorted({r for r, _ in C} | {r for _, r, _ in items})
    Cfacts = sorted(C, key=repr)
    W = {}
    # plain の世界（文の個体なし）: says_d_関係(話者…, x, y)
    def plain(rel_in_col):
        facts = []
        for ch, r, x in items:
            d = len(ch)
            facts.append((f"says_{d}" if rel_in_col else f"says_{d}_{r}", (ch + (r,) + x) if rel_in_col else (ch + x)))
        return list(Cfacts) + facts
    ds = range(1, dr + 1)
    W["T4a"] = dict(label=f"深さと関係ごとの法則 sup_深さ_関係（深さ 1〜{dr}）", data=None, extra=[], world=plain(False),
                    rules=[(f"u_{d}_{r}", [(False, f"says_{d}_{r}", tuple(f"?s{i}" for i in range(d)) + ("?x", "?y")), (False, r, ("?x", "?y"))],
                            [(f"sup_{d}_{r}", tuple(f"?s{i}" for i in range(d)) + ("?x", "?y"))]) for d in ds for r in rels],
                    decode=lambda Wd: {(tuple(x[:-2]), rr, tuple(x[-2:])) for d in ds for rr in rels for x in Wd.by.get(f"sup_{d}_{rr}", ())})
    W["T4b"] = dict(label=f"関係の位置の変数 + 深さごとの法則（深さ 1〜{dr}）", data=None, extra=[], world=plain(True),
                    rules=[(f"u_{d}", [(False, f"says_{d}", tuple(f"?s{i}" for i in range(d)) + ("?r", "?x", "?y")), (False, "?r", ("?x", "?y"))],
                            [(f"sup_{d}", tuple(f"?s{i}" for i in range(d)) + ("?r", "?x", "?y"))]) for d in ds],
                    decode=lambda Wd: {(tuple(x[:d]), x[d], tuple(x[d + 1:])) for d in ds for x in Wd.by.get(f"sup_{d}", ())})
    # 文が個体の世界（全文の形）: 閉包の文と says の文（s_d = says(話者_d, s_{d-1})）
    rf = list(X.reify_facts(Cfacts))
    idx, tops = {}, {}
    for ch, r, x in items:
        cur = ("sk", r) + x                 # 最も内側の文（閉包の文の個体と同じ）
        for sp in reversed(ch):             # 内側から外側へ。ch[-1] が最も内側の話者
            nxt = ("sk", "says", sp, cur)
            idx[nxt] = (sp, cur)
            cur = nxt
        tops[cur] = (ch, r, x)
    for sk, (sp, cur) in idx.items():
        rf += [("fact_verb", (sk, "says")), ("fact_from", (sk, sp)), ("fact_to", (sk, cur))]
    W["T4c"] = dict(label="文が個体の世界 + 2 本の法則（全文の形。深さによらない）", data="reified", extra=[], world=rf,
                    rules=[("u_base", [(False, "fact_verb", ("?f", "?r")), (True, "same", ("?r", "says"))], [("sup", ("?f",))]),
                           ("u_says", [(False, "fact_verb", ("?f", "says")), (False, "fact_to", ("?f", "?g")), (False, "sup", ("?g",))], [("sup", ("?f",))])],
                    decode=lambda Wd: {tops[x[0]] for x in Wd.by.get("sup", ()) if x[0] in tops})
    # T4d: 導く側の項 sk(…) で文の個体を作り、深さによらない 2 本（c_R・c_H。c_S なし）。世界は、入れ子の文を個体（sk の入れ子）で持つ says(話者, 文)
    sayfacts, tops2 = [], {}
    for ch, r, x in items:
        cur = ("sk", r) + x
        for sp in reversed(ch):
            sayfacts.append(("says", (sp, cur)))
            cur = ("sk", "says", sp, cur)
        tops2[cur] = (ch, r, x)
    W["T4d"] = dict(label="関係の位置の変数 + 導く側の項 + 2 本（深さによらない。文の個体は sk の入れ子で、世界に says(話者, 文) で置く）", data=None, extra=[], world=list(Cfacts) + sayfacts,
                    rules=[("u_base", [(False, "?r", ("?x", "?y")), (True, "same", ("?r", "says"))], [("sup", (("sk", "?r", "?x", "?y"),))]),
                           ("u_step", [(False, "says", ("?a", "?s")), (False, "sup", ("?s",))], [("sup", (("sk", "says", "?a", "?s"),))])],
                    decode=lambda Wd: {tops2[x[0]] for x in Wd.by.get("sup", ()) if x[0] in tops2})
    return W


# ---- T6: 健全性の型の主張「導かれた文のうち、導出の記録が 1 件もない文」（記録の層から、法則 omit の記録だけを外して、空でない答えにする）
def t6(src, ref):
    rules0, base = src["rules0"], src["base"]
    # 外す法則: その法則だけが導く文の数が最も多い法則（最初に選んだ法則では、他の法則も同じ文を導いて、基準が空になった。README 手順の追加の記録 6）
    set_base = set(base)
    by_head = {}
    for n, h, ps in ref:
        if h not in set_base:
            by_head.setdefault(h, set()).add(n)
    uniq = Counter(next(iter(ns)) for h, ns in by_head.items() if len(ns) == 1)
    omit = max(sorted({n for n, _, _ in rules0}), key=lambda n: uniq.get(n, 0))
    Wc = X.close(rules0, list(base))
    basef = set(base)
    recorded = {h for n, h, ps in ref if n != omit}
    refT6 = {f for r in Wc.by for f in [(r, xs) for xs in Wc.by[r]] if f not in basef and f not in recorded}
    keep = [r for r in rules0 if r[0] != omit]
    out = {}
    # T6a {}: 関係ごとの規則
    rels = sorted({r for r, _ in Wc.by.items() for _ in [0]})
    rel_ar = {r: len(next(iter(v))) for r, v in Wc.by.items() if v}
    ra = [(f"rec_{n}", p, [("rec__" + h[0], tuple(h[1]))]) for n, p, hs in keep for h in hs]
    ra += [(f"un_{r}", [(False, r, tuple(f"?x{i}" for i in range(k))), (True, "base__" + r, tuple(f"?x{i}" for i in range(k))), (True, "rec__" + r, tuple(f"?x{i}" for i in range(k)))],
            [("unrec__" + r, tuple(f"?x{i}" for i in range(k)))]) for r, k in rel_ar.items()]
    ba = [("base__" + r, xs) for r, xs in base]
    # 規則の頭の関係を、引数の数から作る（記録の規則 rec__関係 の変数は、導く文の引数）
    out["T6a"] = dict(label="関係ごとの記録と検査の規則", rules=ra, extra=ba, data=None, world=list(base),
                      decode=lambda Wd: {(r, tuple(x)) for r in rel_ar for x in Wd.by.get("unrec__" + r, ())})
    ar = sorted(set(rel_ar.values()))
    rb = [(f"rec_{n}", p, [("rec", (h[0],) + tuple(h[1]))]) for n, p, hs in keep for h in hs]
    rb += [(f"un_{k}", [(False, "?r", tuple(f"?x{i}" for i in range(k))), (True, "base", ("?r",) + tuple(f"?x{i}" for i in range(k))), (True, "rec", ("?r",) + tuple(f"?x{i}" for i in range(k)))],
            [("unrec", ("?r",) + tuple(f"?x{i}" for i in range(k)))]) for k in ar]
    out["T6b"] = dict(label="関係の位置の変数 + 引数の数ごとの検査の規則", rules=rb, extra=[("base", (r,) + xs) for r, xs in base], data=None, world=list(base),
                      decode=lambda Wd: {(x[0], tuple(x[1:])) for x in Wd.by.get("unrec", ())})
    rc = [(f"rec_{n}", X.reify_rule((n, p, []))[1], [("rec_s", (("sk", h[0]) + tuple(h[1]),))]) for n, p, hs in keep for h in hs]
    rc += [("un_all", [(False, "fact_verb", ("?f", "?r")), (True, "base_s", ("?f",)), (True, "rec_s", ("?f",))], [("unrec", ("?f",))])]
    out["T6c"] = dict(label="文が個体の世界 + 検査の規則 1 本 + 記録の規則（導く側の項）", rules=rc, extra=[("base_s", (("sk", r) + tuple(xs),)) for r, xs in base], data="reified",
                      world=None, decode=lambda Wd: {sk_dec(x[0]) for x in Wd.by.get("unrec", ())})
    return out, refT6, omit


def cmd_say():
    out = {}
    # ---- T1・T2（P5）
    src = SRC.SOURCES["P5"]()
    Wc = X.close(src["rules0"], list(src["base"]))
    ref = t1_reference(src["rules0"], Wc)
    out["scale"] = dict(P5_rules=len(src["rules0"]), P5_base=len(src["base"]), P5_closure=X.nfacts(Wc), T1_records=len(ref))
    print("規模", out["scale"], flush=True)
    refT2 = {(n, h) for n, h, ps in ref}
    for key, wr in {**t1_writings(src["rules0"]), **t2_writings(src["rules0"])}.items():
        t0 = time.time()
        Wd, cnt = run_write(wr, src["base"], src["rules0"])
        got = wr["decode"](Wd)
        refk = ref if key.startswith("T1") else refT2
        caps = uses(wr["rules"], wr["extra"], wr["data"])
        out[key] = dict(label=wr["label"], rules=len(wr["rules"]), heads=sum(len(r[2]) for r in wr["rules"]), caps=sorted(caps),
                        match=got == refk, n_got=len(got), n_ref=len(refk), scan=cnt["scan"], seconds=round(time.time() - t0, 1),
                        extra_facts=len(wr["extra"]), **{k: wr[k] for k in ("covered", "rest") if k in wr})
        print(key, out[key], flush=True)
    # ---- T6
    w6, ref6, omit = t6(src, ref)
    print("T6 基準: 導出の記録のない文", len(ref6), "（外した法則", omit, "）", flush=True)
    out["T6_scale"] = dict(omit=omit, n_ref=len(ref6))
    for key, wr in w6.items():
        X.reset()
        if key == "T6c":
            # 体系 X の F: 元の法則を、事実の個体化の形（モード 0）に直して評価する
            r0 = [reify_variant(r, 0) for r in src["rules0"]]
            Wd = X.close(r0 + wr["rules"], X.reify_facts(list(src["base"])) + list(wr["extra"]))
        else:
            Wd = X.close(list(src["rules0"]) + wr["rules"], list(src["base"]) + list(wr["extra"]))
        cnt = dict(X.COUNT)
        got = wr["decode"](Wd)
        caps = uses(wr["rules"], wr["extra"], wr["data"])
        out[key] = dict(label=wr["label"], rules=len(wr["rules"]), caps=sorted(caps), match=got == ref6, n_got=len(got), n_ref=len(ref6), scan=cnt["scan"])
        print(key, out[key], flush=True)
    # ---- T3（P3 の基の世界）
    src3 = SRC.SOURCES["P3"]()
    W3, ar = t3_writings(src3["base"])
    out["T3_scale"] = dict(base_sentences=len(set(src3["base"])), relations=len({r for r, _ in src3["base"]}), arities=ar)
    refT3 = set(src3["base"])
    print("T3 規模", out["T3_scale"], flush=True)
    for key, wr in W3.items():
        t0 = time.time()
        X.reset(); Wd = X.close(wr["rules"], wr["world"]); cnt = dict(X.COUNT)
        got = wr["decode"](Wd)
        caps = uses(wr["rules"], wr["extra"], wr["data"])
        out[key] = dict(label=wr["label"], rules=len(wr["rules"]), caps=sorted(caps), match=got == refT3, n_got=len(got), n_ref=len(refT3), scan=cnt["scan"], seconds=round(time.time() - t0, 1))
        print(key, out[key], flush=True)
    # ---- T4
    for maxd in (3, 4, 5):
        C, items, refT4 = t4_world(maxd)
        for dr in (3, 4, 5):
            for key, wr in t4_writings(C, items, dr).items():
                if key in ("T4c", "T4d") and dr != 3:
                    continue
                X.reset(); Wd = X.close(wr["rules"], wr["world"]); cnt = dict(X.COUNT)
                got = wr["decode"](Wd)
                caps = uses(wr["rules"], wr["extra"], wr["data"])
                nm = f"{key}[世界の深さ{maxd}・規則の深さ{dr}]"
                out[nm] = dict(label=wr["label"], rules=len(wr["rules"]), caps=sorted(caps), match=got == refT4, n_got=len(got), n_ref=len(refT4), scan=cnt["scan"])
                print(nm, out[nm], flush=True)
    # ---- 15 案ごとの「言える」（書き方の能力 ⊆ 案の能力 で、基準と同じ答え）
    table = {}
    for cname, caps in cases():
        row = {}
        for stmt, keys in {"T1": [k for k in out if k.startswith("T1")], "T2": [k for k in out if k.startswith("T2")],
                           "T3": ["T3a", "T3b", "T3c", "T3d"], "T6": ["T6a", "T6b", "T6c"], "T4": [k for k in out if k.startswith("T4")]}.items():
            ok = [k for k in keys if k in out and out[k]["match"] and set(out[k]["caps"]) <= caps]
            row[stmt] = ok
        table[cname] = dict(caps=sorted(caps), say=row)
    out["table15"] = table
    dump("say", out)
    return out


if __name__ == "__main__":
    which = sys.argv[1]
    if which == "cost":
        cmd_cost(sys.argv[2:] or ["P4", "P3", "P1", "P2", "P5"])
    else:
        cmd_say()
