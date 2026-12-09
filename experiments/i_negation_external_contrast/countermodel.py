"""実験I I5: M ∖ M⁺ᵁ の文 α について、種に事実を足して、α が偽で、規則と求める法則を満たす世界 M′ を探す。
使い方: python countermodel.py <作業ディレクトリ> <出力する md> [標本の数]"""
import collections
import json
import random
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = Path(sys.argv[1])
OUTMD = sys.argv[2]
NS = int(sys.argv[3]) if len(sys.argv) > 3 else 24
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402

T, O, Dm = tc.build()
V = tc.variables(O)
rules = tc.law_rules(O)
seed_items = T.syntax_facts()
SEED = tc.Facts(seed_items)
seedset = {(r, xs) for r, xss in SEED.by.items() for xs in xss}
F = tc.Facts(seed_items)
assert not tc.evaluate(rules, F, V)
pos = json.load(open(D / "world_posU.json"))
excl = set(pos["excluded"])
FP = tc.Facts(seed_items)
tc.evaluate([(i, l) for i, l in rules if i not in excl], FP, V)
Mset = {(r, xs) for r, xss in F.by.items() for xs in xss}
MP = {(r, xs) for r, xss in FP.by.items() for xs in xss}
diff = sorted(Mset - MP, key=lambda a: (a[0], str(a[1])))
byrel = collections.defaultdict(list)
for a in diff:
    byrel[a[0]].append(a)
rnd = random.Random(0)
sample = []
for rel in sorted(byrel):
    sample += rnd.sample(byrel[rel], min(3, len(byrel[rel])))
rnd.shuffle(sample)
sample = sample[:NS]
allelems = sorted({x for _, xs in seedset for x in xs}, key=str)
CAP, DEPTH = 60, 3


def lits(l, b):
    """導出の束縛 b のもとでの前提: ('neg', 関係, 型) / ('pos', 原子) の並び。"""
    out = []
    for f in l["assume"]:
        neg, r, args = tc.atom(f)
        if tc.counted(f) is not None or r == "same":
            continue
        pat = tuple(b.get(a) if a in V else a for a in args)
        if neg:
            out.append(("neg", r, pat))
        else:
            out.append(("pos", (r, pat)))
    return out


def derivations(atom):
    rel, xs = atom
    out = []
    for lid, l in rules:
        for d in l["derive"]:
            _, r, args = tc.atom(d)
            if r != rel or len(args) != len(xs):
                continue
            b0, ok = {}, True
            for a, x in zip(args, xs):
                if a in V:
                    if b0.get(a, x) != x:
                        ok = False
                        break
                    b0[a] = x
                elif a != x:
                    ok = False
                    break
            if ok:
                for b in tc.matches(l["assume"], F, V, b0):
                    out.append((lid, l, dict(b)))
                    if len(out) >= CAP:
                        return out, True
    return out, False


def fill(r, pat, t):
    xs = []
    for i, p in enumerate(pat):
        if p is not None:
            xs.append(p)
        else:
            col = sorted({x[i] for x in F.by.get(r, ())}, key=str) or allelems
            xs.append(col[t % len(col)])
    return (r, tuple(xs))


def falsify(atom, t, depth, seen):
    if atom in seedset:
        return None, "種の文"
    if atom in seen:
        return None, "循環"
    ds, over = derivations(atom)
    if over:
        return None, "導出が多すぎる"
    adds = set()
    for lid, l, b in ds:
        ls = lits(l, b)
        ls = ls[t % len(ls):] + ls[:t % len(ls)] if ls else ls
        plan, why = None, "個数・same の前提のみ"
        for lt in ls:
            if lt[0] == "neg":
                plan = [fill(lt[1], lt[2], t)]
                break
        if plan is None and depth > 0:
            for lt in ls:
                if lt[0] == "pos" and lt[1] in Mset:
                    sub, w = falsify(lt[1], t, depth - 1, seen | {atom})
                    if sub is not None:
                        plan = list(sub)
                        break
                    why = w
        if plan is None:
            return None, why
        adds |= set(plan)
    return adds, ""


md = ["# 実験I I5 結果（自動生成）\n",
      f"M ∖ M⁺ᵁ: {len(diff)} 文、{len(byrel)} 関係。関係ごとに3つまで選び、{len(sample)} 文を標本にした（乱数の種 0）。1文あたり最大5通り試す。", "",
      "| 文 α | 結果 | 足した事実の数 | 試行 | 理由・違反 |", "|---|---|---|---|---|"]
ok_n, ng = 0, collections.Counter()
t0 = time.time()
for atom in sample:
    res, why, nadd, tr = "反例なし", "", 0, 0
    for t in range(5):
        tr = t + 1
        adds, w = falsify(atom, t, DEPTH, frozenset())
        if adds is None:
            why = w
            continue
        adds = adds - seedset
        F2 = tc.Facts(seed_items + [(r, xs) for r, xs in adds])
        viol = tc.evaluate(rules, F2, V)
        if atom[1] in F2.by.get(atom[0], ()):
            why = "α が残った"
            continue
        if viol:
            why = f"求める法則の違反 {len(viol)} 件（{viol[0][0]}）"
            continue
        res, nadd, why = "反例あり", len(adds), ""
        break
    ok_n += res == "反例あり"
    if res != "反例あり":
        ng[why.split("（")[0]] += 1
    md.append(f"| {T.rels if False else atom[0]}{atom[1]} | {res} | {nadd} | {tr} | {why} |".replace("None", "?"))
    print(atom[0], res, why, f"{time.time() - t0:.0f}s", flush=True)
md += ["", f"反例あり: {ok_n} / {len(sample)}。反例なし: {len(sample) - ok_n}（理由: {dict(ng)}）。",
       "反例ありは、その M′ が、規則と求める法則を一階の文として読んだ T の、種を含むモデルで、α が偽であることを示す（一意名仮説のもとで）。反例なしは、導かれることの証拠ではない。"]
open(OUTMD, "w", encoding="utf-8").write("\n".join(md) + "\n")
