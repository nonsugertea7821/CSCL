#!/usr/bin/env python3
"""原始リテラルの曖昧度 A(p)（README.md の手順）。"""
import sys, os, json, hashlib, collections, itertools, signal
import networkx as nx
from networkx.algorithms.isomorphism import DiGraphMatcher

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl", "bootstrap", "type_checker"))
import type_checker as T

O = T.load(T.root_name())
SKIP = {"display", "gloss", "verbatim"}
ROOTS = ["any", "continuant", "occurrent"]
PRIM = {**{r: "root" for r in ROOTS}, **{b: "base" for b in O["base"]}, **{a: "axis" for a in O["axes"]}}


def short(x):
    return x.split(".")[-1]


NODES = {short(k) for k in O["nodes"]}
INDS = {short(k): v for k, v in O["individuals"].items()}
VARS = {k for k, v in INDS.items() if short(str(v.get("is", ""))) == "variable"}
DEFS = (NODES | set(INDS)) - set(PRIM) - VARS
TIMEOUT = 60


class Builder:
    def __init__(self):
        self.G = nx.DiGraph()
        self.n = 0
        self.names = {}

    def new(self, label):
        v = self.n
        self.n += 1
        self.G.add_node(v, l=label)
        return v

    def named(self, key, label):
        if key not in self.names:
            self.names[key] = self.new(label)
        return self.names[key]

    def edge(self, u, lab, v):
        e = self.new("E:" + str(lab))
        self.G.add_edge(u, e)
        self.G.add_edge(e, v)

    def enc(self, x, scope):
        if isinstance(x, dict):
            v = self.new("dict")
            for k, val in x.items():
                if k in SKIP:
                    continue
                if short(str(k)) in PRIM:
                    # 手順の変更（3回目の結果のあと）: キーが原始リテラル（例: at の count）のとき、その頂点につなぐ
                    pr = self.new("keypair")
                    self.edge(v, "kp", pr)
                    self.edge(pr, "key", self.named(("P", short(str(k))), "P:" + PRIM[short(str(k))]))
                    self.edge(pr, "val", self.enc(val, scope))
                    continue
                self.edge(v, "k:" + str(k), self.enc(val, scope))
            return v
        if isinstance(x, (list, tuple)):
            v = self.new("list")
            for i, val in enumerate(x):
                self.edge(v, "i:%d" % i, self.enc(val, scope))
            return v
        if isinstance(x, str):
            s = short(x)
            if s in PRIM:
                return self.named(("P", s), "P:" + PRIM[s])
            if s in VARS:
                return self.named(("V", scope, s), "var")
            if s in DEFS:
                return self.named(("D", s), "def")
            return self.named(("C", x), "const:" + x)
        return self.named(("C", repr(x)), "const:" + repr(x))

    def item(self, name, body):
        d = self.named(("D", name), "def")
        self.edge(d, "def", self.enc(body, name))


def build(scope):
    b = Builder()
    for p in PRIM:
        b.named(("P", p), "P:" + PRIM[p])
    if scope == "A":
        for k, l in O["laws"].items():
            b.item(k, {h: l[h] for h in ("assume", "derive", "require", "govern")})
    if scope in ("B", "C", "D"):
        # 手順の変更（初回の結果のあと）: 軸と基礎の関係の宣言を入れる
        for p, sec in [(a, "axes") for a in O["axes"]] + [(x, "base") for x in O["base"]]:
            b.edge(b.named(("P", p), "P:" + PRIM[p]), "decl", b.enc(O[sec][p], p))
        for k, n in O["nodes"].items():
            b.item(short(k), n)
    if scope in ("C", "D"):
        for k, v in O["individuals"].items():
            b.item(short(k), v)
        for i, f in enumerate(O["facts"]):
            b.edge(b.named(("F", i), "fact"), "f", b.enc(f, "fact%d" % i))
    if scope == "D":
        for sec in ("grammar", "runtime"):
            for k, v in O[sec].items():
                b.edge(b.named(("S", sec, k), "const:%s.%s" % (sec, k)), "sec", b.enc(v, "%s.%s" % (sec, k)))
    return b


def refine(G, labels):
    col = {v: labels[v] for v in G}
    for _ in range(60):
        new = {}
        for v in G:
            s = sorted(col[u] for u in G.successors(v))
            p = sorted(col[u] for u in G.predecessors(v))
            new[v] = hashlib.sha1(repr((col[v], s, p)).encode()).hexdigest()[:16]
        if len(set(new.values())) == len(set(col.values())):
            col = new
            break
        col = new
    return col


def hist(col):
    return tuple(sorted(collections.Counter(col.values()).items()))


class TO(Exception):
    pass


def alarm(*a):
    raise TO()


def iso(Gp, Gq):
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(TIMEOUT)
    try:
        m = DiGraphMatcher(Gp, Gq, node_match=lambda a, b: a["l"] == b["l"])
        r = m.is_isomorphic()
    except TO:
        r = None
    finally:
        signal.alarm(0)
    return r


def run_scope(scope):
    b = build(scope)
    G = b.G
    pv = {p: b.names[("P", p)] for p in PRIM}
    base = {v: G.nodes[v]["l"] for v in G}
    marked = {}
    for p, v in pv.items():
        lab = dict(base)
        lab[v] = base[v] + "*"
        marked[p] = lab
    hs = {p: hist(refine(G, marked[p])) for p in PRIM}
    res = {"vertices": G.number_of_nodes(), "edges": G.number_of_edges(), "pairs": {}}
    for p, q in itertools.combinations(PRIM, 2):
        if PRIM[p] != PRIM[q]:
            continue
        if hs[p] != hs[q]:
            res["pairs"][f"{p}|{q}"] = "differ"
            continue
        Gp = G.copy()
        Gq = G.copy()
        for g, who in ((Gp, p), (Gq, q)):
            for v in g:
                g.nodes[v]["l"] = marked[who][v]
        # G(p) と G(q) の同型: p・q の目印を、互いに対応させる
        r = iso(Gp, Gq) if not _same(G, pv[p], pv[q]) else True
        if r is None and scope in ("C", "D") and exact_swap(p, q, scope):
            r = True
        res["pairs"][f"{p}|{q}"] = "same" if r is True else ("timeout" if r is None else "differ_iso")
    return res


def exact_swap(a, b, scope="C"):
    """補助（2回目の結果のあと）: a・b の名前を全データで入れ替えて、データが完全に一致するか。一致すれば、名前だけが違う（十分条件）。"""
    def sw(x):
        if isinstance(x, dict):
            return {sw(k): sw(v) for k, v in x.items()}
        if isinstance(x, list):
            return [sw(i) for i in x]
        if isinstance(x, str):
            s = short(x)
            return b if s == a else a if s == b else x
        return x

    def canon(swap):
        out = []
        for sect in ("nodes", "individuals", "axes", "base") + (("grammar", "runtime") if scope == "D" else ()):
            for k, v in O[sect].items():
                v = {kk: vv for kk, vv in v.items() if kk not in SKIP} if isinstance(v, dict) else v
                kk = k
                if swap:
                    v = sw(v)
                    if sect in ("axes", "base", "grammar", "runtime"):
                        kk = sw(k)
                out.append(json.dumps([sect, kk, v], sort_keys=True, ensure_ascii=False))
        for f in O["facts"]:
            out.append(json.dumps(["fact", sw(f) if swap else f], sort_keys=True, ensure_ascii=False))
        return sorted(out)
    return canon(False) == canon(True)


def _same(G, u, v):
    """どちらも、辺を持たない頂点（どの式にも現れない）なら、入れ替えて同じ。"""
    return G.degree(u) == 0 and G.degree(v) == 0


def orbits(res):
    uf = {p: p for p in PRIM}

    def f(x):
        while uf[x] != x:
            x = uf[x]
        return x
    und = []
    for k, v in res["pairs"].items():
        p, q = k.split("|")
        if v == "same":
            uf[f(p)] = f(q)
        elif v == "timeout":
            und.append(k)
    groups = collections.defaultdict(list)
    for p in PRIM:
        groups[f(p)].append(p)
    return {p: sorted(groups[f(p)]) for p in PRIM}, und


def main():
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    out = {}
    lines = []
    for scope in ("A", "B", "C", "D"):
        r = run_scope(scope)
        orb, und = orbits(r)
        out[scope] = {"vertices": r["vertices"], "edges": r["edges"], "pairs": r["pairs"],
                      "A": {p: len(orb[p]) for p in PRIM}, "orbit": orb, "undecided": und}
        print(scope, r["vertices"], r["edges"], "判定できなかった:", und)
    lines.append("| 原始リテラル | 種別 | A(p) 範囲A（法則） | A(p) 範囲B（ノードの式） | A(p) 範囲C（ノード・個体・事実） | A(p) 範囲D（C と文法・runtime） | 範囲 D の軌道 |")
    lines.append("|---|---|---|---|---|---|---|")
    for p in PRIM:
        lines.append(f"| {p} | {PRIM[p]} | {out['A']['A'][p]} | {out['B']['A'][p]} | {out['C']['A'][p]} | {out['D']['A'][p]} | {', '.join(out['D']['orbit'][p])} |")
    open(os.path.join(HERE, "results", "table.md"), "w").write("\n".join(lines))
    json.dump(out, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
    print("\n".join(lines))


if __name__ == "__main__":
    main()
