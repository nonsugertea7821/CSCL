"""手順3: 軸の要素の対に、意味一致の候補 P1〜P4（実験F の定義）と、次元と換算の比で区別するか（KS）を当てる。
P5（D3 で区別されない）は、検査器の D3 が要るので、ここでは再計算しない。判定はしない。
使い方: python3 -I experiments/ax_distinction_axiom/count.py   結果は results/count.json。"""
import itertools, json
from fractions import Fraction
from pathlib import Path
HERE = Path(__file__).resolve().parent
AX = ["yen", "dollar", "euro", "sai", "cm", "people", "days", "hours"]
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
C0 = {}
C1 = {("dollar", "yen"): 150, ("euro", "yen"): 160, ("days", "hours"): 24}   # (a, b): 1 a = r b

def ratios(conv, els):
    """換算の組（無向、逆数を使う）から、つながった2つの要素の比 u→w（1 u = r w）を求める。つながらなければ None。"""
    adj = {e: [] for e in els}
    for (a, b), r in conv.items():
        adj[a].append((b, Fraction(r))); adj[b].append((a, 1 / Fraction(r)))
    R = {}
    for u in els:
        seen = {u: Fraction(1)}; st = [u]
        while st:
            x = st.pop()
            for y, r in adj[x]:
                if y not in seen: seen[y] = seen[x] * r; st.append(y)   # 1 u = seen[x] x、1 x = r y
        R[u] = seen
    return R

def scale_ref(conv, els):
    """基準の単位（次元ごとに、換算でつながった要素の中の、最初の要素）への比。換算が書かれていない要素は None。"""
    R = ratios(conv, els); out = {}
    for u in els:
        comp = sorted(R[u], key=els.index)
        out[u] = R[u][comp[0]] if len(comp) > 1 else None
        # 基準の要素自身は、つながった相手がいれば 1
        if len(comp) > 1 and comp[0] == u: out[u] = Fraction(1)
    return out

def preds(u, v, kind, conv, els):
    R = ratios(conv, els); S = scale_ref(conv, els)
    same_kind = kind[u] == kind[v]
    p1 = same_kind
    p2 = same_kind and v in R[u]
    p3 = same_kind and v in R[u] and R[u][v] == 1
    p4 = same_kind and all(R[u].get(w) == R[v].get(w) for w in els if w not in (u, v))
    ks = same_kind and S[u] == S[v]   # Σ = {kind, scale}。換算が書かれていない同士は、None == None で同じ
    return dict(P1=p1, P2=p2, P3=p3, P4=p4, KS=ks)

def table(kind, conv):
    els = list(kind)
    out = {}
    for u, v in itertools.combinations(els, 2):
        out[f"{u}~{v}"] = preds(u, v, kind, conv, els)
    return out

res = {}
for name, conv in [("C0", C0), ("C1", C1)]:
    t = table(KIND, conv)
    res[name] = {"pairs": 28, "counts": {p: sum(1 for x in t.values() if x[p]) for p in ["P1", "P2", "P3", "P4", "KS"]},
                 "flagged": {p: [k for k, x in t.items() if x[p]] for p in ["P1", "P2", "P3", "P4", "KS"]}}

# 足す要素（C1 の 8 要素に、1つずつ足す。足した要素と、既存の要素の対のうち、各候補が意味一致と言う対）
def add(name, kind, conv_extra):
    k = dict(KIND); k[name] = kind
    conv = dict(C1); conv.update(conv_extra)
    els = list(k)
    return {e: preds(name, e, k, conv, els) for e in AX}

ADD = {
    "pound（金額、1 pound = 190 yen）": add("pound", "money", {("pound", "yen"): 190}),
    "yen2（金額、1 yen2 = 1 yen）": add("yen2", "money", {("yen2", "yen"): 1}),
    "yen2（金額、換算を書かない）": add("yen2", "money", {}),
    "meter（長さ、1 meter = 100 cm）": add("meter", "length", {("meter", "cm"): 100}),
    "yen2（次元 currency、1 yen2 = 1 yen）": add("yen2", "currency", {("yen2", "yen"): 1}),
}
res["add"] = {k: {p: [e for e, x in v.items() if x[p]] for p in ["P1", "P2", "P3", "P4", "KS"]} for k, v in ADD.items()}
(HERE / "results").mkdir(exist_ok=True)
(HERE / "results" / "count.json").write_text(json.dumps(res, ensure_ascii=False, indent=1, default=str), encoding="utf-8")
print(json.dumps({k: res[k]["counts"] for k in ("C0", "C1")}, ensure_ascii=False))
print(json.dumps({k: res["C1"]["flagged"][k] for k in res["C1"]["flagged"]}, ensure_ascii=False))
for k, v in res["add"].items(): print(k, v)
