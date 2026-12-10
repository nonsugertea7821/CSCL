"""実験W。使い方: python -I run.py"""
import collections, copy, json, os, sys, time, importlib
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker"))
os.chdir(ROOT)
import clingo
import type_checker as T
from encode import encode

# 実験M の B_RULES（cand_b_from_M.py）。そのまま使う。
src = open(os.path.join(HERE, "cand_b_from_M.py"), encoding="utf-8").read()
s0 = src.index("B_RULES = ["); s1 = src.index("\n]\n", s0) + 3
ns = {}; exec(src[s0:s1], ns); B0 = ns["B_RULES"]

def B1_rules():
    r = ["np(A,B) :- probe(A,B).", "np(B,A) :- np(A,B).",
         "w(J,X,Y) :- stage(J), np(A,B), obj(A,X), obj(B,Y).",
         "w(J,U,V) :- w(J,X,Y), dict(X), dict(Y), child(X,K,U), child(Y,K,V).",
         "w(J,U,V) :- w(J,X,Y), lst(X), lst(Y), el(X,U), el(Y,V).",
         "w(J-1,P,Q) :- w(J,X,Y), J > 0, refto(X,A), refto(Y,B), A != B, obj(A,P), obj(B,Q).",
         "dist(J,X,Y) :- w(J,X,Y), dict(X), dict(Y), key(X,K), not key(Y,K).",
         "dist(J,X,Y) :- w(J,X,Y), dict(X), dict(Y), key(Y,K), not key(X,K).",
         "dist(J,X,Y) :- w(J,X,Y), dict(X), dict(Y), child(X,K,U), child(Y,K,V), dist(J,U,V).",
         "dist(J,X,Y) :- w(J,X,Y), lit(X), lit(Y), X != Y.",
         "dist(J,X,Y) :- w(J,X,Y), J > 0, refto(X,A), refto(Y,B), A != B, obj(A,P), obj(B,Q), dist(J-1,P,Q).",
         "dist(J,X,Y) :- w(J,X,Y), lit(X), dict(Y). dist(J,X,Y) :- w(J,X,Y), lit(X), lst(Y). dist(J,X,Y) :- w(J,X,Y), lit(X), refto(Y,B).",
         "dist(J,X,Y) :- w(J,X,Y), dict(X), lit(Y). dist(J,X,Y) :- w(J,X,Y), dict(X), lst(Y). dist(J,X,Y) :- w(J,X,Y), dict(X), refto(Y,B).",
         "dist(J,X,Y) :- w(J,X,Y), lst(X), lit(Y). dist(J,X,Y) :- w(J,X,Y), lst(X), dict(Y). dist(J,X,Y) :- w(J,X,Y), lst(X), refto(Y,B).",
         "dist(J,X,Y) :- w(J,X,Y), refto(X,A), lit(Y). dist(J,X,Y) :- w(J,X,Y), refto(X,A), dict(Y). dist(J,X,Y) :- w(J,X,Y), refto(X,A), lst(Y).",
         "dist(J,X,Y) :- w(J,X,Y), lst(X), lst(Y), len(X,L1), len(Y,L2), L1 != L2.",
         "dist(J,X,Y) :- w(J,X,Y), lst(X), lst(Y), el(X,U), not match(J,U,Y).",
         "dist(J,X,Y) :- w(J,X,Y), lst(X), lst(Y), el(Y,V), not match2(J,V,X).",
         "match(J,U,Y) :- w(J,X,Y), el(X,U), el(Y,V), not dist(J,U,V).",
         "match2(J,V,X) :- w(J,X,Y), el(Y,V), el(X,U), not dist(J,U,V)."]
    return r

class Obs:
    def __init__(s): s.rules = []; s.edges = set(); s.n = 0
    def rule(s, choice, head, body):
        s.n += 1
        for h in head:
            for b in body:
                s.edges.add((h, abs(b), b < 0))
    def weight_rule(s, choice, head, lower, body):
        s.n += 1
        for h in head:
            for b, _ in body:
                s.edges.add((h, abs(b), b < 0))

def neg_in_scc(edges):
    g = collections.defaultdict(list)
    for h, b, n in edges: g[h].append(b)
    idx, low, on, st, comp, c = {}, {}, set(), [], {}, 0
    for root in list(g):
        if root in idx: continue
        stack = [(root, iter(g[root]))]; idx[root] = low[root] = c; c += 1; st.append(root); on.add(root)
        while stack:
            v, it = stack[-1]
            for u in it:
                if u not in idx:
                    idx[u] = low[u] = c; c += 1; st.append(u); on.add(u); stack.append((u, iter(g[u]))); break
                elif u in on: low[v] = min(low[v], idx[u])
            else:
                stack.pop()
                if stack: low[stack[-1][0]] = min(low[stack[-1][0]], low[v])
                if low[v] == idx[v]:
                    while True:
                        x = st.pop(); on.discard(x); comp[x] = v
                        if x == v: break
    return sum(1 for h, b, n in edges if n and h in comp and comp.get(h) == comp.get(b))

def refinements(N):
    """sig_classes の細分の回数（類が変わる回数）。"""
    drop = ("display", "gloss"); cls = {q: 0 for q in N}
    def canon(x):
        if isinstance(x, str): return f"<{cls[x]}>" if x in N else json.dumps(x, ensure_ascii=False)
        if isinstance(x, dict): return "{" + ",".join(f"{json.dumps(k)}:{canon(v)}" for k, v in sorted(x.items())) + "}"
        if isinstance(x, list): return "[" + ",".join(sorted(canon(v) for v in x)) + "]"
        return json.dumps(x, default=str)
    n, k = 1, 0
    while True:
        keys = {q: (cls[q], canon({a: v for a, v in N[q].items() if a not in drop})) for q in N}
        ids = {x: i for i, x in enumerate(sorted(set(keys.values())))}; cls = {q: ids[keys[q]] for q in N}
        if len(ids) == n: return k
        n = len(ids); k += 1

def ref_cycles(N):
    """ノードの式が参照するノードのグラフの、循環（強連結成分で、大きさ2以上か自己参照）の数。"""
    def refs(x, out):
        if isinstance(x, str) and x in N: out.add(x)
        elif isinstance(x, dict): [refs(v, out) for k, v in x.items() if k not in ("display", "gloss")]
        elif isinstance(x, list): [refs(v, out) for v in x]
    g = {q: set() for q in N}
    for q in N: refs({k: v for k, v in N[q].items() if k not in ("display", "gloss")}, g[q])
    selfref = sum(1 for q in g if q in g[q])
    edges = {(h, b, False) for h in g for b in g[h]}
    # 強連結成分の大きさ
    import itertools
    sys.setrecursionlimit(20000)
    idx, low, on, st, comps, c = {}, {}, set(), [], [], [0]
    def sc(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for u in g[v]:
            if u not in idx: sc(u); low[v] = min(low[v], low[u])
            elif u in on: low[v] = min(low[v], idx[u])
        if low[v] == idx[v]:
            comp = []
            while True:
                x = st.pop(); on.discard(x); comp.append(x)
                if x == v: break
            comps.append(comp)
    for v in g:
        if v not in idx: sc(v)
    return dict(self_refs=selfref, scc_size_ge2=sum(1 for cp in comps if len(cp) > 1), max_scc=max(len(cp) for cp in comps))

def worlds():
    Tc, O, Dm, out = T.check_all()
    L = dict(Tc.N)
    La = copy.deepcopy(L)
    for q in sorted(L)[:40]:
        La["alias_" + q] = copy.deepcopy(L[q])
    return {"L": L, "L+alias": La}

def evaluate(N, ref, rules, extra, name):
    ids, facts, H = encode(N)
    import random; random.seed(0)
    shape, rg = collections.defaultdict(list), collections.defaultdict(list)
    for q, n in N.items():
        shape[json.dumps({k: ("R" if isinstance(v, str) and v in N else ("L", len(v)) if isinstance(v, list) else "D" if isinstance(v, dict) else v)
                          for k, v in n.items() if k not in ("display", "gloss")}, sort_keys=True, ensure_ascii=False, default=str)].append(ids[q])
    for q, c in ref.items(): rg[c].append(ids[q])
    probes = set()
    for g in rg.values(): probes |= {(a, b) for a in g for b in g if a < b}
    for g in shape.values():
        prs = [(a, b) for a in g for b in g if a < b]
        probes |= set(prs) if len(prs) <= 4000 else set(random.sample(prs, 4000))
    prog = "\n".join(facts + extra + [f"probe({a},{b})." for a, b in sorted(probes)] + rules)
    ctl = clingo.Control(["--models=2", "--warn=none"]); obs = Obs(); ctl.register_observer(obs)
    t0 = time.time(); ctl.add("base", [], prog); ctl.ground([("base", [])]); t1 = time.time()
    n, first, dkey = 0, set(), None
    objof = {int(a): int(o) for f in facts for a, o in __import__("re").findall(r"obj\((\d+),(\d+)\)", f)}
    with ctl.solve(yield_=True) as h:
        for m in h:
            n += 1
            if n == 1:
                for s in m.symbols(atoms=True):
                    if s.name == "dist":
                        a = s.arguments
                        if len(a) == 3 and a[0].number == KMAX[0]: first.add((a[1].number, a[2].number))
                        elif len(a) == 2: first.add((a[0].number, a[1].number))
    refid = {ids[q]: c for q, c in ref.items()}
    rule_eq = {(a, b) for a, b in probes if (objof[a], objof[b]) not in first}
    ref_eq = {(a, b) for a, b in probes if refid[a] == refid[b]}
    return dict(probes=len(probes), ground_rules=obs.n, atom_edges=len(obs.edges), neg_edges=sum(1 for e in obs.edges if e[2]),
                neg_edges_in_scc=neg_in_scc(obs.edges), models=n, ground_s=round(t1 - t0, 1), solve_s=round(time.time() - t1, 1),
                rule_equal=len(rule_eq), ref_equal=len(ref_eq), disagree=len(rule_eq ^ ref_eq))

KMAX = [0]
if __name__ == "__main__":
    res = {}
    for wn, N in worlds().items():
        ref = T.sig_classes(N); K = refinements(N)
        res[wn] = dict(nodes=len(N), classes=len(set(ref.values())), refinements=K, ref_graph=ref_cycles(N))
        print(wn, res[wn], flush=True)
        KMAX[0] = 0
        res[wn]["B0"] = evaluate(N, ref, B0, [], "B0"); print(" B0", res[wn]["B0"], flush=True)
        KMAX[0] = K + 1
        res[wn]["B1"] = evaluate(N, ref, B1_rules(), [f"stage({j})." for j in range(K + 2)], "B1"); print(" B1", res[wn]["B1"], flush=True)
    json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
