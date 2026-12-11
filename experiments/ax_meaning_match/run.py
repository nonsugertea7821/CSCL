"""実験F（issue #55）: 意味一致の定義の候補 P1〜P5 を、軸の要素の対に当て、D3・併合と照らす。
使い方: python3 -I experiments/ax_meaning_match/run.py [CMT のルート]   結果は results/summary.json。判定はしない。"""
import collections, itertools, json, os, subprocess, sys
from fractions import Fraction
from pathlib import Path
import yaml
HERE = Path(__file__).resolve().parent
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
AXES = ["yen", "dollar", "euro", "sai", "cm", "people", "days", "hours"]
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
# 換算（a→b の比 r: a の1 が b の r）。C1。
CONV = {"C0": {}, "C1": {("dollar", "yen"): Fraction(150), ("euro", "yen"): Fraction(160), ("days", "hours"): Fraction(24)}}

def ratios(conv):
    """換算の比の表 R[(a, b)]（向きを問わずたどって積。a→b の比）。つながらなければ無い。"""
    R = {}
    for a in AXES:
        R[(a, a)] = Fraction(1); todo = [a]
        while todo:
            x = todo.pop()
            for (s, t), r in conv.items():
                for p, q, rr in ((s, t, r), (t, s, 1 / r)):
                    if p == x and (a, q) not in R: R[(a, q)] = R[(a, x)] * rr; todo.append(q)
    return R
def d3_wrong(u, w, R):
    """軸の要素の対 (u, w) を D3 が誤りと言うか（実験AK の d3 と同じ。軸の上下 extends は、単位の軸どうしでは無い）。"""
    if KIND[u] != KIND[w]: return True
    return u != w and (u, w) not in R
def P1(u, v, R): return KIND[u] == KIND[v]
def P2(u, v, R): return P1(u, v, R) and (u, v) in R
def P3(u, v, R): return P2(u, v, R) and R[(u, v)] == 1
def P4(u, v, R):
    return P1(u, v, R) and all(R.get((u, w)) == R.get((v, w)) for w in AXES if w not in (u, v))
def P5(u, v, R):
    return all(d3_wrong(u, w, R) == d3_wrong(v, w, R) for w in AXES)
PRED = {"P1": P1, "P2": P2, "P3": P3, "P4": P4, "P5": P5}

def load_concepts():
    sys.path.insert(0, str(HERE))
    axes, quant = {}, {}
    paths = [os.path.relpath(os.path.join(dp, f), CMT) for dp, _, fs in os.walk(CMT) for f in fs if f.endswith(".yaml")]
    for p in paths:
        if not (p.startswith("cscl/library/") or p.startswith("exp/src/")) or "/results/" in p: continue
        try: d = yaml.safe_load(open(os.path.join(CMT, p), encoding="utf-8").read())
        except Exception: continue
        if not isinstance(d, dict): continue
        stem = os.path.basename(p)[:-5]
        for n, b in (d.get("nodes") or {}).items():
            if isinstance(b, dict) and isinstance(b.get("axis"), str): quant[f"{stem}.{n}"] = b["axis"]
    quant.update({"subj.money_usd": "dollar", "subj.money_eur": "euro"})
    return quant

if __name__ == "__main__":
    out = {"pairs": {}, "counts": {}, "agree": {}}
    quant = load_concepts()
    per_axis = collections.Counter(a for a in quant.values() if a in AXES)
    out["concepts_per_axis"] = dict(per_axis)
    Rs = {c: ratios(CONV[c]) for c in CONV}
    pairs = list(itertools.combinations(AXES, 2))
    for u, v in pairs:
        row = {}
        for c in CONV:
            R = Rs[c]
            for k, f in PRED.items(): row[f"{k}_{c}"] = bool(f(u, v, R))
            row[f"d3_{c}"] = bool(d3_wrong(u, v, R))
            nuv = per_axis[u] * per_axis[v] * 2   # 概念の順序つきの対（両方向）
            row[f"concept_pairs"] = nuv
            row[f"d3_concept_pairs_wrong_{c}"] = nuv if d3_wrong(u, v, R) else 0
        out["pairs"][f"{u}~{v}"] = row
    for c in CONV:
        for k in PRED:
            col = f"{k}_{c}"; out["counts"][col] = dict(n=sum(r[col] for r in out["pairs"].values()), pairs=[p for p, r in out["pairs"].items() if r[col]])
        cols = [f"{k}_{c}" for k in PRED]
        for a, b in itertools.combinations(cols, 2):
            out["agree"][f"{a}|{b}"] = sum(out["pairs"][p][a] == out["pairs"][p][b] for p in out["pairs"])
    merges = json.load(open(HERE / "data" / "al_post_hoc_merge.json", encoding="utf-8"))["merges"]
    out["merges"] = {}
    for m, rec in merges.items():
        a, b = m.split("→"); key = f"{a}~{b}" if f"{a}~{b}" in out["pairs"] else f"{b}~{a}"
        out["merges"][m] = dict(witness_pairs=rec["witness_pairs"], d3_C0=rec["C0"], d3_C1=rec["C1"],
                                predicates={f"{k}_{c}": out["pairs"][key][f"{k}_{c}"] for c in CONV for k in PRED})
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "summary.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
