"""実験M 手順4: 候補B（深さによらない1組の再帰規則）。
(1) 述語の依存の辺（肯定・否定）から、層別できるか（否定を通る再帰が無いか）を調べる。候補A（深さを展開）も同じ方法で調べる。
(2) clingo で、probe 上の対を評価し、参照と比べる（安定モデルの数、最初のモデルでの一致）。
使い方: python cand_b.py <作業ディレクトリ> <段> <出力する json>"""
import collections, json, random, re, sys, time
from pathlib import Path
import clingo
from encode import encode

D, stage, out = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
J = json.load(open(D / f"nodes_{stage}.json")); N, ref = J["N"], J["cls"]
ids, facts, H = encode(N)

B_RULES = [
    "np(A,B) :- probe(A,B).", "np(B,A) :- np(A,B).",
    "w(X,Y) :- np(A,B), obj(A,X), obj(B,Y).",
    "w(U,V) :- w(X,Y), dict(X), dict(Y), child(X,K,U), child(Y,K,V).",
    "w(U,V) :- w(X,Y), lst(X), lst(Y), el(X,U), el(Y,V).",
    "w(P,Q) :- w(X,Y), refto(X,A), refto(Y,B), A != B, obj(A,P), obj(B,Q).",
    "dist(X,Y) :- w(X,Y), dict(X), dict(Y), key(X,K), not key(Y,K).",
    "dist(X,Y) :- w(X,Y), dict(X), dict(Y), key(Y,K), not key(X,K).",
    "dist(X,Y) :- w(X,Y), dict(X), dict(Y), child(X,K,U), child(Y,K,V), dist(U,V).",
    "dist(X,Y) :- w(X,Y), lit(X), lit(Y), X != Y.",
    "dist(X,Y) :- w(X,Y), refto(X,A), refto(Y,B), A != B, obj(A,P), obj(B,Q), dist(P,Q).",
    "dist(X,Y) :- w(X,Y), lit(X), dict(Y). dist(X,Y) :- w(X,Y), lit(X), lst(Y). dist(X,Y) :- w(X,Y), lit(X), refto(Y,B).",
    "dist(X,Y) :- w(X,Y), dict(X), lit(Y). dist(X,Y) :- w(X,Y), dict(X), lst(Y). dist(X,Y) :- w(X,Y), dict(X), refto(Y,B).",
    "dist(X,Y) :- w(X,Y), lst(X), lit(Y). dist(X,Y) :- w(X,Y), lst(X), dict(Y). dist(X,Y) :- w(X,Y), lst(X), refto(Y,B).",
    "dist(X,Y) :- w(X,Y), refto(X,A), lit(Y). dist(X,Y) :- w(X,Y), refto(X,A), dict(Y). dist(X,Y) :- w(X,Y), refto(X,A), lst(Y).",
    "dist(X,Y) :- w(X,Y), lst(X), lst(Y), len(X,L1), len(Y,L2), L1 != L2.",
    "dist(X,Y) :- w(X,Y), lst(X), lst(Y), el(X,U), not match(U,Y).",
    "dist(X,Y) :- w(X,Y), lst(X), lst(Y), el(Y,V), not match2(V,X).",
    "match(U,Y) :- w(X,Y), el(X,U), el(Y,V), not dist(U,V).",
    "match2(V,X) :- w(X,Y), el(Y,V), el(X,U), not dist(U,V).",
]


def pkey(lit):
    """述語の名前に、先頭の整数の引数（段・高さ）を足したもの。別の段の同じ名前は、別の関係として数える（関係の名前ごとに層を決める型検査器に合わせる）。"""
    m = re.match(r"([a-z_][a-z_0-9]*)\((.*)", lit)
    name, args = m.group(1), m.group(2)
    lead = []
    for a in re.split(r",", args):
        a = a.strip().rstrip(")")
        if re.fullmatch(r"\d+", a):
            lead.append(a)
        else:
            break
    return name + ("_" + "_".join(lead) if lead else "")


def dep_graph(rules):
    """規則の文字列から、述語の依存（頭 ← 本体の述語、否定か）を取る。"""
    edges = set()
    for r in rules:
        for one in re.split(r"(?<=\))\.\s+", r.strip().rstrip(".") + "."):
            one = one.strip().rstrip(".")
            if ":-" not in one:
                continue
            head, body = one.split(":-", 1)
            hp = pkey(head.strip())
            lits, depth, cur = [], 0, ""
            for ch in body:
                if ch == "(": depth += 1
                if ch == ")": depth -= 1
                if ch == "," and depth == 0:
                    lits.append(cur.strip()); cur = ""
                else:
                    cur += ch
            lits.append(cur.strip())
            for l in lits:
                neg = l.startswith("not ")
                m = re.match(r"(?:not\s+)?([a-z_][a-z_0-9]*)\(", l)
                if m:
                    edges.add((hp, pkey(re.sub(r"^not\s+", "", l)), neg))
    return edges


def neg_cycles(edges):
    """否定の辺が、強連結成分の中にあるか（あれば層別できない）。"""
    g = collections.defaultdict(set)
    for h, b, n in edges:
        g[h].add(b)
    idx, low, on, st, comp, c = {}, {}, set(), [], {}, [0]

    def sc(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for u in g[v]:
            if u not in idx:
                sc(u); low[v] = min(low[v], low[u])
            elif u in on:
                low[v] = min(low[v], idx[u])
        if low[v] == idx[v]:
            while True:
                x = st.pop(); on.discard(x); comp[x] = v
                if x == v: break
    sys.setrecursionlimit(10000)
    for v in list(g):
        if v not in idx: sc(v)
    return sorted({(h, b) for h, b, n in edges if n and comp.get(h) is not None and comp.get(h) == comp.get(b)})


sys.argv = [sys.argv[0]]
import importlib.util
src = open(Path(__file__).with_name("cand_a.py")).read()
ns = {}
exec(src[src.index("def rules(K, H):"):src.index("import random\n")], {"__name__": "x"}, ns)
rules_a = ns["rules"](5, H)
res = {"stage": stage}
for name, rs in (("A（K=5）", rules_a), ("B", B_RULES)):
    e = dep_graph(rs)
    res[f"strat_{name}"] = {"述語の依存の辺": len(e), "否定を通る再帰の辺（頭, 本体）": neg_cycles(e)}
print(json.dumps(res, ensure_ascii=False, indent=1))
# 候補B の clingo 評価
random.seed(0)
shape, refgroups = collections.defaultdict(list), collections.defaultdict(list)
for q, n in N.items():
    shape[json.dumps({k: ("R" if isinstance(v, str) and v in N else ("L", len(v)) if isinstance(v, list) else "D" if isinstance(v, dict) else v)
                      for k, v in n.items() if k not in ("display", "gloss")}, sort_keys=True, ensure_ascii=False, default=str)].append(ids[q])
for q, c in ref.items():
    refgroups[c].append(ids[q])
probes = set()
for g in refgroups.values():
    probes |= {(a, b) for a in g for b in g if a < b}
for g in shape.values():
    prs = [(a, b) for a in g for b in g if a < b]
    probes |= set(prs) if len(prs) <= 4000 else set(random.sample(prs, 4000))
res["probes"] = len(probes)
prog = "\n".join(facts + [f"probe({a},{b})." for a, b in sorted(probes)] + B_RULES)
t0 = time.time()
ctl = clingo.Control(["--models=2", "--warn=none"])
ctl.add("base", [], prog)
ctl.ground([("base", [])])
t1 = time.time()
n, first = 0, set()
objof = {}
for f in facts:
    for a_, o_ in re.findall(r"obj\((\d+),(\d+)\)", f):
        objof[int(a_)] = int(o_)
with ctl.solve(yield_=True) as h:
    for m in h:
        n += 1
        if n == 1:
            first = {(s.arguments[0].number, s.arguments[1].number) for s in m.symbols(atoms=True) if s.name == "dist"}
res["B_models"] = n
res["B_ground_s"], res["B_solve_s"] = round(t1 - t0, 1), round(time.time() - t1, 1)
refid = {ids[q]: c for q, c in ref.items()}
rule_eq = {(a, b) for a, b in probes if (objof[a], objof[b]) not in first}
ref_eq = {(a, b) for a, b in probes if refid[a] == refid[b]}
res["B_on_probes"] = {"rule_equal": len(rule_eq), "ref_equal": len(ref_eq), "disagree": len(rule_eq ^ ref_eq),
                      "rule_only": len(rule_eq - ref_eq), "ref_only": len(ref_eq - rule_eq)}
json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False))
