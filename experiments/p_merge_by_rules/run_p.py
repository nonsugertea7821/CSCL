"""実験P 手順3: 世界ごとに、置換した見方 eq_R の規則を評価し、Python の直接の計算と比べる。
使い方: python run_p.py [段...]（既定は base d0 d1）。結果は results/<段>.json に書く。"""
import collections
import json
import resource
import sys
import time
from pathlib import Path

from common import tc, V, STRUCT_RULES, with_aliases, base_facts
from gen_subst import subst_rules, subst_laws

OUT = Path(__file__).parent / "results"
OUT.mkdir(exist_ok=True)
stages = sys.argv[1:] or ["base", "d0", "d1"]
for stage in stages:
    N, alias = with_aliases(stage)
    t0 = time.time()
    bf = base_facts(N)
    rels = sorted({r for r, _ in bf})
    F = tc.Facts(tc.structure_facts(N))
    for r, xs in bf:
        F.add(r, xs)
    rules = STRUCT_RULES + subst_rules(rels) + subst_laws(rels)
    t1 = time.time()
    viol = tc.evaluate(rules, F, V)
    t2 = time.time()
    # Python の直接の計算（sig_classes の類から、規則を使わずに eq_R を作る）
    cls = tc.sig_classes(N)
    by = collections.defaultdict(list)
    for q, c in cls.items():
        by[c].append(q)
    mem = lambda x: by[cls[x]] if x in cls else [x]
    want = {r: set() for r in rels}
    for r, (p, q) in bf:
        for p2 in mem(p):
            for q2 in mem(q):
                want[r].add((p2, q2))
    per, same_all = {}, True
    for r in rels:
        base_set = {xs for rr, xs in bf if rr == r}
        got = set(F.by.get("eq_" + r, ()))
        defic_rules, defic_py = len(got - base_set), len(want[r] - base_set)
        per[r] = {"R": len(base_set), "eq_R": len(got), "不足(規則)": defic_rules, "不足(Python)": defic_py, "一致": got == want[r]}
        same_all &= got == want[r]
    # 置換可能性（Python の直接の確認）: 同じ類の組について、eq_R の行と列が揃うか
    bad_py = 0
    for r in rels:
        rows = collections.defaultdict(set); cols = collections.defaultdict(set)
        for p, q in want[r]:
            rows[p].add(q); cols[q].add(p)
        for g in by.values():
            for p in g:
                for q in g:
                    if p < q and (rows[p] != rows[q] or cols[p] != cols[q]):
                        bad_py += 1
    pl = [v for v in viol if v[0].startswith("pl_")]
    other = [v for v in viol if not v[0].startswith("pl_")]
    res = {"段": stage, "ノード": len(N), "別名": len(alias), "基礎の関係": len(rels), "基礎の文": len(bf),
           "規則(eq_R)": len(subst_rules(rels)), "法則(置換可能性)": len(subst_laws(rels)),
           "eq_Rの文": sum(len(F.by.get("eq_" + r, ())) for r in rels),
           "不足(規則)": sum(p["不足(規則)"] for p in per.values()), "不足(Python)": sum(p["不足(Python)"] for p in per.values()),
           "全関係で eq_R が Python と一致": same_all,
           "置換可能性の違反(規則の法則)": len(pl), "置換可能性の違反(Python)": bad_py, "他の違反": len(other),
           "秒(準備)": round(t1 - t0, 1), "秒(評価)": round(t2 - t1, 1),
           "最大メモリMB": round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024), "関係ごと": per}
    (OUT / f"{stage}.json").write_text(json.dumps(res, ensure_ascii=False, indent=1))
    print({k: v for k, v in res.items() if k != "関係ごと"}, flush=True)
