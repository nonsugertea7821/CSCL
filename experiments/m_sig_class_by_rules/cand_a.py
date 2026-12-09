"""実験M 手順3: 候補A（深さを展開した規則）を clingo で評価し、参照の類と比べる。
使い方: python cand_a.py <作業ディレクトリ> <段> <K> <出力する json>"""
import collections, json, sys, time
from pathlib import Path
import clingo
from encode import encode

D, stage, K, out = Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]), sys.argv[4]
J = json.load(open(D / f"nodes_{stage}.json")); N, ref = J["N"], J["cls"]
ids, facts, H = encode(N)
inv = {v: k for k, v in ids.items()}


def rules(K, H):
    r = []
    # 第1層: 式の最上位の、リテラルまたは鍵の違いで、区別できる組を除く（EDB への否定だけ）
    r += ["np(A,B) :- probe(A,B).",
          "np(B,A) :- np(A,B).",
          "np(A,B) :- w(X,Y), refto(X,A), refto(Y,B), A != B.",
          "topdiff(A,B) :- np(A,B), obj(A,X), obj(B,Y), key(X,K), not key(Y,K).",
          "topdiff(A,B) :- np(A,B), obj(A,X), obj(B,Y), child(X,K,T), lit(T), key(Y,K), not child(Y,K,T).",
          "topdiff(A,B) :- topdiff(B,A).",
          "cand(A,B) :- np(A,B), not topdiff(A,B).",
          "w(X,Y) :- np(A,B), obj(A,X), obj(B,Y)."]
    r += ["w(U,V) :- w(X,Y), dict(X), dict(Y), child(X,K,U), child(Y,K,V).",
          "w(U,V) :- w(X,Y), lst(X), lst(Y), el(X,U), el(Y,V)."]
    r += ["cc(0,A,B) :- cand(A,B)."]
    for j in range(K + 1):
        # 高さ 0: リテラルは同じ項、参照は同じ類
        r += [f"eq({j},0,X,X) :- hgt(X,0).",
              f"eq({j},0,X,Y) :- w(X,Y), refto(X,A), refto(Y,B), cc({j},A,B).",
              f"eq({j},0,X,Y) :- w(X,Y), dict(X), dict(Y), hgt(X,0), hgt(Y,0).",
              f"eq({j},0,X,Y) :- w(X,Y), lst(X), lst(Y), hgt(X,0), hgt(Y,0)."]
        for h in range(1, H + 1):
            p, c = f"{j},{h}", f"{j},{h - 1}"
            r += [f"eq({p},X,Y) :- eq({c},X,Y).",
                  f"keydiff({p},X,Y) :- w(X,Y), dict(X), dict(Y), key(X,K), not key(Y,K).",
                  f"keydiff({p},X,Y) :- w(X,Y), dict(X), dict(Y), key(Y,K), not key(X,K).",
                  f"bad({p},X,Y) :- w(X,Y), dict(X), dict(Y), child(X,K,U), child(Y,K,V), hgt(U,Hu), Hu < {h}, hgt(V,Hv), Hv < {h}, not eq({c},U,V).",
                  f"eq({p},X,Y) :- w(X,Y), dict(X), dict(Y), hgt(X,Hx), Hx <= {h}, hgt(Y,Hy), Hy <= {h}, not keydiff({p},X,Y), not bad({p},X,Y).",
                  f"match({p},U,Y) :- w(X,Y), el(Y,V), el(X,U), eq({c},U,V).",
                  f"lbad1({p},X,Y) :- w(X,Y), lst(X), lst(Y), el(X,U), not match({p},U,Y).",
                  f"lbad2({p},X,Y) :- w(X,Y), lst(X), lst(Y), el(Y,V), el(X,U0), not match({p},V,X).",
                  f"match({p},V,X) :- w(X,Y), el(X,U), el(Y,V), eq({c},U,V).",
                  f"eq({p},X,Y) :- w(X,Y), lst(X), lst(Y), len(X,L), len(Y,L), hgt(X,Hx), Hx <= {h}, hgt(Y,Hy), Hy <= {h}, not lbad1({p},X,Y), not lbad2({p},X,Y)."]
        r += [f"cc({j + 1},A,B) :- cc({j},A,B), obj(A,X), obj(B,Y), eq({j},{H},X,Y)."]
    return r


import random
random.seed(0)
shape = collections.defaultdict(list)
for q, n in N.items():
    shape[json.dumps({k: ("R" if isinstance(v, str) and v in N else ("L", len(v)) if isinstance(v, list) else "D" if isinstance(v, dict) else v)
                      for k, v in n.items() if k not in ("display", "gloss")}, sort_keys=True, ensure_ascii=False, default=str)].append(ids[q])
refgroups = collections.defaultdict(list)
for q, c in ref.items():
    refgroups[c].append(ids[q])
probes = set()
for g in refgroups.values():                       # 参照で同じ類の組は、すべて入れる
    probes |= {(a, b) for a in g for b in g if a < b}
for g in shape.values():                           # 形が同じ組: 小さいブロックはすべて、大きいブロックは、4,000 組を抽出
    prs = [(a, b) for a in g for b in g if a < b]
    probes |= set(prs) if len(prs) <= 4000 else set(random.sample(prs, 4000))
facts = facts + [f"probe({a},{b})." for a, b in sorted(probes)]
prog = "\n".join(facts + rules(K, H))
t0 = time.time()
ctl = clingo.Control(["--models=2", "--warn=none"])
ctl.add("base", [], prog)
ctl.ground([("base", [])])
t1 = time.time()
atoms, n = collections.defaultdict(set), 0
with ctl.solve(yield_=True) as h:
    for m in h:
        n += 1
        if n == 1:
            for s in m.symbols(atoms=True):
                if s.name == "cc":
                    j, a, b = (x.number for x in s.arguments)
                    atoms[j].add((a, b))
t2 = time.time()


refid = {ids[q]: c for q, c in ref.items()}
res = {"stage": stage, "K": K, "H": H, "nodes": len(ids), "facts": len(facts), "rules": len(rules(K, H)), "models": n,
       "probes": len(probes), "ground_s": round(t1 - t0, 1), "solve_s": round(t2 - t1, 1), "by_level": {}}
for j in sorted(atoms):
    rule_eq = {(a, b) for a, b in atoms[j] if a < b}
    pr = {(a, b) for a, b in probes}
    ref_eq = {(a, b) for a, b in pr if refid[a] == refid[b]}
    got = rule_eq & pr
    res["by_level"][j] = {"rule_equal_on_probes": len(got), "ref_equal_on_probes": len(ref_eq),
                          "agree_on_probes": len(pr) - len(got ^ ref_eq), "disagree": len(got ^ ref_eq),
                          "rule_only": len(got - ref_eq), "ref_only": len(ref_eq - got)}
json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False))
