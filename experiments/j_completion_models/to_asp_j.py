"""実験J（実験I の to_asp.py を改変）: 各規則の本体に not off を足し、{off}. と :- off. を足して、grounder に解き切らせない。完備化（支持されたモデル）と安定モデルを数える。
元の docstring: 実験I I1・I4: 導く規則と種を clingo に翻訳し、安定モデルと ground の正の依存の循環を調べる。
使い方: python to_asp.py <world.json> <出力する md>"""
import collections
import json
import sys

import clingo

W = json.load(open(sys.argv[1]))
rels, same = W["rels"], W["rels"].index("same")
E = lambda i: f"e{i}"
Q = lambda r: f"q{r}"
stats = collections.Counter()


def arg(x, bound, anon=False, fresh=None):
    if x >= 0:
        return E(x)
    v = -x - 1
    if v in bound:
        return f"V{v}"
    if anon:
        return "_"
    return fresh()


prog, facts = [], []
for f in W["seed"]:
    facts.append(f"{Q(f[0])}({','.join(E(x) for x in f[1:])}).")

for r in W["rules"]:
    if not r["derive"]:
        continue
    for d in r["derive"]:
        bound, body, dropped = set(), [], False
        for a in r["assume"]:
            xs = a["a"]
            negish = a["n"] == 1 or a["c"] is not None
            known = lambda x: x >= 0 or (-x - 1) in bound
            if a["r"] == same:
                x, y = xs
                X, Y = arg(x, bound | {-x - 1} if x < 0 and False else bound, fresh=lambda: "?"), arg(y, bound, fresh=lambda: "?")
                if not negish:
                    if known(x) and known(y):
                        body.append(f"{X} = {Y}")
                    elif known(x) or known(y):
                        vx = x if not known(x) else y   # 束縛されていない側
                        known_side = y if vx == x else x
                        body.append(f"V{-vx - 1} = {E(known_side) if known_side >= 0 else 'V' + str(-known_side - 1)}")
                        bound.add(-vx - 1)
                    else:
                        stats["肯定の same で両方が束縛されない規則（除いた）: " + r["id"]] += 1
                        dropped = True
                        break
                else:
                    if known(x) and known(y):
                        body.append(f"{X} != {Y}")
                    else:
                        stats["否定の same で束縛されない変数（前提を真として省いた）"] += 1
                continue
            if a["c"] is not None:
                cnt, k = [], [0]

                def fresh():
                    k[0] += 1
                    cnt.append(f"T{k[0]}")
                    return cnt[-1]

                args = ",".join(arg(x, bound, fresh=fresh) for x in xs)
                op, n = a["c"]
                cmp = {"eq": "=", "gt": ">", "ge": ">=", "lt": "<", "le": "<="}.get(op)
                if cmp:
                    body.append(f"#count{{ {','.join(cnt) if cnt else '0'} : {Q(a['r'])}({args}) }} {cmp} {n}")
                continue
            if a["n"] == 1:
                body.append(f"not {Q(a['r'])}({','.join(arg(x, bound, anon=True) for x in xs)})")
                continue
            args = []
            for x in xs:
                args.append(arg(x, bound, fresh=lambda x=x: f"V{-x - 1}"))
                if x < 0:
                    bound.add(-x - 1)
            body.append(f"{Q(a['r'])}({','.join(args)})")
        if dropped:
            continue
        head_args = []
        for x in d["a"]:
            if x >= 0:
                head_args.append(E(x))
            elif (-x - 1) in bound:
                head_args.append(f"V{-x - 1}")
            else:
                head_args.append(E(r["vn"][-x - 1]))
                stats["導く文に前提で束縛されない変数"] += 1
        body.append("not off")
        prog.append(f"{Q(d['r'])}({','.join(head_args)}) :- {', '.join(body)}.")


class Obs:
    def __init__(self):
        self.edges = collections.defaultdict(set)
        self.rules = 0

    def rule(self, choice, head, body):
        self.rules += 1
        for h in head:
            for b in body:
                if b > 0:
                    self.edges[h].add(b)

    def weight_rule(self, choice, head, lower, body):
        self.rules += 1
        for h in head:
            for b, _ in body:
                if b > 0:
                    self.edges[h].add(b)


obs = Obs()
ctl = clingo.Control(["--models=0", "--warn=none"])
ctl.register_observer(obs, replace=False)
ctl.add("base", [], "\n".join(facts + prog + ["{ off }.", ":- off."]))
ctl.ground([("base", [])])
nonempty = None


def enum(extra, limit=3):
    c = clingo.Control([f"--models={limit}", "--warn=none"] + extra)
    c.add("base", [], "\n".join(facts + prog + ["{ off }.", ":- off."]))
    c.ground([("base", [])])
    out = []
    with c.solve(yield_=True) as h:
        for m in h:
            out.append(frozenset(((int(s.name[1:]), tuple(int(a.name[1:]) for a in s.arguments)) for s in m.symbols(atoms=True) if s.name.startswith("q"))))
        res = h.get()
    return out, res


models, res = enum([])
supp, res2 = enum(["--supp-models"])

M = frozenset((f[0], tuple(f[1:])) for f in W["py"])


def sccs(edges):
    idx, low, on, st, out, c = {}, {}, set(), [], [], [0]
    for root in list(edges):
        if root in idx:
            continue
        work = [(root, iter(sorted(edges.get(root, ()))))]
        idx[root] = low[root] = c[0]
        c[0] += 1
        st.append(root)
        on.add(root)
        while work:
            v, it = work[-1]
            adv = False
            for u in it:
                if u not in idx:
                    idx[u] = low[u] = c[0]
                    c[0] += 1
                    st.append(u)
                    on.add(u)
                    work.append((u, iter(sorted(edges.get(u, ())))))
                    adv = True
                    break
                elif u in on:
                    low[v] = min(low[v], idx[u])
            if adv:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == idx[v]:
                comp = []
                while True:
                    x = st.pop()
                    on.discard(x)
                    comp.append(x)
                    if x == v:
                        break
                out.append(comp)
    return out


cyc = [c for c in sccs(obs.edges) if len(c) > 1 or c[0] in obs.edges.get(c[0], ())]
md = ["# 実験J 結果（自動生成）\n",
      f"翻訳した ASP: 事実 {len(facts)} 件、規則 {len(prog)} 件（各規則の本体に not off を足した）。clingo {clingo.__version__}。",
      "翻訳の取り決めで記録した件数: " + (", ".join(f"{k}: {v}" for k, v in stats.items()) or "なし"), "",
      "## ground の構造（I4 の61原子と比べる）",
      f"観察者が受け取った ground の規則の数: {obs.rules}。正の依存の辺に入る原子: {len(obs.edges)}。",
      f"循環（大きさ2以上、または自己ループ）をなす強連結成分: {len(cyc)} 個、そこに入る原子: {sum(len(c) for c in cyc)}。",
      f"tight（循環なし）: {'はい' if not cyc else 'いいえ'}"]
if cyc:
    names = {}
    for sym in ctl.symbolic_atoms:
        names[ctl.symbolic_atoms[sym.symbol].literal] = sym.symbol
    cnt = collections.Counter()
    for c in cyc:
        for a in c:
            s_ = names.get(a)
            cnt[rels[int(s_.name[1:])] if s_ else "?"] += 1
    md.append("循環に入る原子の関係: " + ", ".join(f"{k}: {v}" for k, v in cnt.most_common(12)))
for title, ms, r_ in (("安定モデル（最大3）", models, res), ("支持されたモデル（`--supp-models`、最大3）", supp, res2)):
    md += ["", f"## {title}", f"clingo の結果: {'充足可能' if r_.satisfiable else '充足不能'}。列挙した数: {len(ms)}" + ("（上限3に達した: 3つ以上）" if len(ms) >= 3 else "")]
    for i, m in enumerate(ms):
        md.append(f"- モデル{i}: {len(m)} 文。M（{len(M)} 文）にだけ ある: {len(M - m)}、モデル{i}にだけ ある: {len(m - M)}")
        dm = collections.Counter(rels[r] for r, t in m - M)
        dM = collections.Counter(rels[r] for r, t in M - m)
        if dm: md.append("  - モデルにだけ ある文の関係別: " + ", ".join(f"{k}: {v}" for k, v in dm.most_common(15)))
        if dM: md.append("  - M にだけ ある文の関係別: " + ", ".join(f"{k}: {v}" for k, v in dM.most_common(15)))
        for r, t in sorted(list(m - M))[:5]:
            md.append(f"  - モデル{i}にだけ: {rels[r]}{t}（要素: {[W['elems'][x] for x in t]}）")
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md) + "\n")
print("\n".join(md))
