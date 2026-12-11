"""構造の類を導く規則（cscl/library/structure/）が、型検査器の sig_classes と同じ分割を与えるかを確かめる（ADR 0009）。
使い方: python cscl/bootstrap/sig_class/test_sig_class.py
ライブラリの式に、別名（表示語だけが違う写し）を足した世界（d0: 名詞の別名、d1: 動詞の別名と、それを使う名詞の別名）で、
規則が導いた同値（sc_cc_K）と、sig_classes の類を、全組で比べる。"""
import copy
import os
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
os.environ["CSCL_CONFIG"] = "cscl.sig_class.yaml"
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402

T, O, _ = tc.build()
assert not tc.errors, tc.errors[:3]
V = tc.variables(O)
rules = tc.law_rules(O)
K = max(int(r[0].split("_")[-1]) for r in rules if r[0].startswith("scl_cc_") and r[0].split("_")[-1].isdigit())
N0 = {k: v for k, v in T.N.items()}
SUF = "_alias"


def with_aliases(stage):
    N = copy.deepcopy(N0)
    verbs = {k for k in N if k.split(".")[-1].startswith("v_")}
    xs = [k for k, v in N0.items() if isinstance(v.get("mod"), list) and any(isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in verbs for m in v["mod"])]
    if stage == "base":
        return N, []
    used = sorted({m["of"][0] for x in xs for m in N0[x]["mod"] if isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in verbs})
    alias = []
    if stage == "d1":
        for v in used:
            N[v + SUF] = copy.deepcopy(N0[v]); N[v + SUF]["display"] = str(N0[v].get("display")) + "（別名）"
            alias.append((v, v + SUF))
    for x in xs:
        a = copy.deepcopy(N0[x]); a["display"] = str(N0[x].get("display")) + "（別名）"
        if stage == "d1":
            for m in a["mod"]:
                if isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in used:
                    m["of"] = [m["of"][0] + SUF, *m["of"][1:]]
        N[x + SUF] = a
        alias.append((x, x + SUF))
    return N, alias


ok = True
for stage in ("base", "d0", "d1"):
    N, alias = with_aliases(stage)
    t0 = time.time()
    F = tc.Facts(tc.structure_facts(N))
    viol = tc.evaluate(rules, F, V)
    got = {frozenset(x) for x in F.by.get(f"sc_cc_{K}", ())}
    cls = tc.sig_classes(N)
    by = {}
    for q, c in cls.items():
        by.setdefault(c, []).append(q)
    want = {frozenset((a, b)) for g in by.values() for a in g for b in g if a != b}
    match = got == want
    ok &= match
    print(f"{stage}: ノード {len(N)}、別名 {len(alias)}、規則の同値 {len(got)}、sig_classes の同じ類の組 {len(want)}、"
          f"{'一致' if match else '不一致 規則のみ %d / sig_classes のみ %d' % (len(got - want), len(want - got))}、"
          f"求める文の違反 {len(viol)}、{time.time() - t0:.0f} 秒")
sys.exit(0 if ok else 1)
