#!/usr/bin/env python3
"""混在の体系 M1 の依存グラフ（関係を節点とする。辺は前提の関係 → 頭の関係。否定の前提なら否定の辺）を、Lean の定義として書き出す。
変数の関係は、宣言の事実（mixed.decl_instances）で展開する。使い方（experiments/uniform_x で）: python3 ../mixed_forms/gen_lean.py P1 > ../mixed_forms/lean/Cycle_P1.lean"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "uniform_x"))
import sources as SRC
import mixed as M

name = sys.argv[1].upper()
src = SRC.SOURCES[name]()
ar = M.rel_arities(src)
ans = {r for r in src["ans"] if r in ar}

def graph(bridged):
    rules, extra, P = M.build_M(src, False, bridged, ar)
    E = {}
    for _, p, h in M.decl_instances(rules, extra):
        for rh, ha in h:
            for n, rp, pa in p:
                E[(rp, rh)] = E.get((rp, rh), False) or n
    return E

def neg_cyc(E):
    adj = {}
    for (a, b) in E: adj.setdefault(a, set()).add(b)
    def reach(a):
        seen, st = {a}, [a]
        while st:
            v = st.pop()
            for w in adj.get(v, ()):
                if w not in seen: seen.add(w); st.append(w)
        return seen
    return sum(1 for (a, b), n in E.items() if n and a in reach(b))

def emit(nm, E):
    nodes = sorted({a for e in E for a in e})
    ni = {a: i for i, a in enumerate(nodes)}
    es = ", ".join(f"({ni[a]}, {ni[b]}, {'true' if n else 'false'})" for (a, b), n in sorted(E.items()))
    print("/-- " + nm + ": 節点 = " + ", ".join(f"{i}:{a}" for a, i in ni.items()) + " -/")
    print(f"def {nm} : List Edge := [{es}]")
    print(f"def {nm}_n : Nat := {len(ni)}")

ns = f"Cycle{name}"
print(f"/- #271 の限界（{name} の混在 M1 の層の循環）。`gen_lean.py {name}` が出す。 -/")
print(f"namespace {ns}")
print("abbrev Edge := Nat × Nat × Bool   -- (前提の関係, 頭の関係, 否定の辺か)")
print("def step (es : List Edge) (S : List Nat) : List Nat := (S ++ (es.filter (fun e => S.contains e.1)).map (fun e => e.2.1)).eraseDups")
print("def reach (es : List Edge) (n a : Nat) : List Nat := (List.range n).foldl (fun S _ => step es S) [a]")
print("/-- 否定の辺 (a, b) で、b から a に戻れるもの。 -/")
print("def negCyc (es : List Edge) (n : Nat) : List (Nat × Nat) := (es.filter (fun e => e.2.2 && (reach es n e.2.1).contains e.1)).map (fun e => (e.1, e.2.1))")
emit("edgesAll", graph(set(ar)))
emit("edgesAns", graph(ans))
Ea, Eb = graph(set(ar)), graph(ans)
print("set_option maxRecDepth 100000")
print("set_option maxHeartbeats 4000000")
print(f"/-- 橋渡しの範囲がすべての関係のとき、否定を通る循環に入る否定の辺の本数 -/")
print(f"theorem all_count : (negCyc edgesAll edgesAll_n).length = {neg_cyc(Ea)} := by decide +kernel")
print(f"/-- 橋渡しの範囲が答えの関係だけのとき -/")
print(f"theorem ans_count : (negCyc edgesAns edgesAns_n).length = {neg_cyc(Eb)} := by decide +kernel")
print("#eval (negCyc edgesAll edgesAll_n)")
print("#eval (negCyc edgesAns edgesAns_n)")
print(f"end {ns}")
