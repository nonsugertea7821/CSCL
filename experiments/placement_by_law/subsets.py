"""追加 2: 領域の部分集合ごとの置ける領域の数、法則が参照する領域の集合の種類、型検査器が与える関係を syntax に置いた分類。"""
import collections, itertools, json, sys
from pathlib import Path
sys.argv = ["run.py"]
import runpy
g = runpy.run_path(str(Path(__file__).resolve().parent / "run.py"))
D, sees, O, T, law_dom, leaves = g["D"], g["sees"], g["O"], g["T"], g["law_dom"], g["leaves"]
order = ["signature", "ontology", "syntax", "runtime", "std", "ja_basic", "en_basic"]


def lowest(doms):
    cands = [d for d in order if all(e in sees[d] for e in doms)]
    return cands, [d for d in cands if not any(e != d and e in sees[d] for e in cands)]


table, zero = collections.Counter(), []
for r in range(1, 8):
    for sub in itertools.combinations(order, r):
        cands, low = lowest(sub)
        table[len(low) if len(low) < 2 else 2] += 1
        if not cands:
            zero.append(list(sub))
# 法則ごとの参照する領域の集合
derived = collections.defaultdict(set)
for lid0, l0 in O["laws"].items():
    for a in l0.get("derive") or []:
        if isinstance(a, dict) and isinstance(a.get("is"), str):
            derived[a["is"]].add(law_dom[lid0])
checker_rels = set()
kinds_orig, kinds_syn, sets = collections.Counter(), collections.Counter(), collections.Counter()
sample = []
for lid, l in O["laws"].items():
    actual, words = law_dom[lid], set()
    for part in ("assume", "derive", "require", "govern"):
        for a in l.get(part) or []:
            words |= set(leaves(a))
    doms, unres = set(), set()
    for w in words:
        n = T.resolve(w, actual)
        if n is not None:
            doms.add(T.domain(n))
        elif w in O["base"]:
            doms.add("signature" if w == "same" else "ontology")
        elif w in O["axes"]:
            doms.add("ontology")
        elif w in ("true", "false") or w.startswith("var"):
            continue
        elif w in derived:
            doms |= derived[w]
        else:
            unres.add(w)
    checker_rels |= unres
    sets[tuple(sorted(doms, key=order.index))] += 1
    for name, extra in (("orig", set()), ("syntax", {"syntax"} if unres else set())):
        d2 = doms | extra
        cands, low = lowest(d2)
        k = "a_一致" if len(low) == 1 and low[0] == actual else "b_最下より上" if len(low) == 1 and actual in cands else "c_複数" if len(low) > 1 else "d_該当なし"
        (kinds_orig if name == "orig" else kinds_syn)[k] += 1
        if name == "syntax" and k != "a_一致" and len(sample) < 8:
            sample.append({"law": lid, "actual": actual, "low": low, "doms": sorted(d2)})
res = {"subsets_by_lowest_count": {"0": table[0], "1": table[1], "2以上": table[2]}, "subsets_without_host": zero,
       "law_domain_sets": [{"doms": list(k), "laws": v} for k, v in sorted(sets.items(), key=lambda kv: -kv[1])],
       "laws_with_hostless_set": sum(v for k, v in sets.items() if not lowest(k)[0]),
       "orig": dict(kinds_orig), "checker_relations_as_syntax": dict(kinds_syn), "checker_relations": sorted(checker_rels), "non_matching_after": sample}
Path(__file__).resolve().parent.joinpath("results", "subsets.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps({k: res[k] for k in ("subsets_by_lowest_count", "subsets_without_host", "laws_with_hostless_set", "orig", "checker_relations_as_syntax", "checker_relations", "non_matching_after")}, ensure_ascii=False))
print(len(sets), [ (list(k), v) for k, v in sorted(sets.items(), key=lambda kv: -kv[1])])
