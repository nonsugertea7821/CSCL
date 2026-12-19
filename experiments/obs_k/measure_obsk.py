#!/usr/bin/env python3
"""≈_k の世界の測定。法則で導いた文の数を数え、Python で直接数えた値と突き合わせる。
使い方: python3 experiments/obs_k/measure_obsk.py K   （build_obsk.py K のあと、リポジトリの根から）"""
import collections, json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
import type_checker as TC
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2
T, O, Dm = TC.build()
F = TC.Facts(T.syntax_facts())
DIRECT = len(sys.argv) > 2 and sys.argv[2] == "direct"   # 法則を評価せず、直接の数えだけ出す（K が小さく、類が大きいと、法則の評価が長い）
if DIRECT:
    viol = []
    TC.evaluate([r for r in TC.law_rules(O) if r[0].endswith("int_named_by")], F, TC.variables(O))   # ν だけ導く
else:
    viol = TC.evaluate(TC.law_rules(O), F, TC.variables(O))
cnt = lambda r: len(F.by.get(r, ()))
law = {r: cnt(r) for r in ("int_r_named_by", "ok_r_obs", "ok_r_interp", "ok_r_ext", "ok_r_syn")}
# 直接の数え
cls = TC.sig_classes(T.N, K)
nu = {(a, b) for a, (b,) in [(xs[0], (xs[1],)) for xs in F.by.get("int_r_named_by", ())]}
by_cls = collections.defaultdict(set)
for q, c in cls.items():
    by_cls[c].add(q)
# ν は語 → 概念。I_k(w, y) = ν(w, x) かつ cls[x] == cls[y]
I = {(w, y) for (w, x) in nu for y in by_cls.get(cls.get(x), ())}
ext = {p for p in I if p not in nu}
words = collections.defaultdict(set)
for w, y in I:
    words[cls[y]].add(w)
syn = sum(len(ws) * (len(ws) - 1) for ws in words.values())   # 順序つきの組（法則の ok_r_syn は順序つき）
sizes = collections.Counter(cls.values())
direct = {"類の数": len(sizes), "最大の類": max(sizes.values()), "ν": len(nu), "I_k": len(I), "拡張 E_k": len(ext), "同義の組 S_k": syn}
other = [v for v in viol if not str(v[0]).startswith("ok_")]
print(json.dumps({"K": K, "法則で導いた文の数": law, "直接の数え": direct, "他の違反の数": len(other)}, ensure_ascii=False, indent=1))
