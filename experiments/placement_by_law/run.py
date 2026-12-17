"""法則の領域を、参照する語の領域から導けるかを数える（README の手順）。"""
import collections, contextlib, io, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "cscl" / "bootstrap" / "type_checker"))
import type_checker as tc

with contextlib.redirect_stdout(io.StringIO()):
    T, O, _ = tc.build()
D = O["domains"]
sees = {d: {d} for d in D}
changed = True
while changed:
    changed = False
    for d in D:
        for u in D[d]["uses"]:
            new = sees[u] - sees[d]
            if new:
                sees[d] |= new
                changed = True
law_dom = dict(xs for r, xs in T.syntax_facts() if r == "law_domain")


def leaves(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, dict):
        for k in ("is", "from", "to"):
            if k in x:
                yield from leaves(x[k])
    elif isinstance(x, list):
        for y in x:
            yield from leaves(y)


derived = collections.defaultdict(set)   # 法則が導く関係名 → 導く法則の領域
for lid0, l0 in O["laws"].items():
    for a in l0.get("derive") or []:
        if isinstance(a, dict) and isinstance(a.get("is"), str):
            derived[a["is"]].add(law_dom[lid0])
rows, cnt = [], collections.Counter()
empty = 0
unresolved = collections.Counter()
by_dom = collections.defaultdict(collections.Counter)
layered_ok = 0
ex = collections.defaultdict(list)
for lid, l in O["laws"].items():
    actual = law_dom[lid]
    words = set()
    for part in ("assume", "derive", "require", "govern"):
        for a in l.get(part) or []:
            words |= set(leaves(a))
    nodes = {}
    for w in words:
        n = T.resolve(w, actual)
        if n is not None:
            nodes[w] = T.domain(n)
        elif w in O["base"]:   # 基礎の関係: same は signature、ほかは ontology（`base:` を書いたファイル）
            nodes[w] = "signature" if w == "same" else "ontology"
        elif w in O["axes"]:   # 軸は ontology（`axes:` を書いたファイル）
            nodes[w] = "ontology"
        elif w in ("true", "false"):   # 値のリテラル
            continue
        elif w in derived:   # 法則が導く関係名: 導く法則の領域をすべて見る必要がある
            for i, dd in enumerate(sorted(derived[w])):
                nodes[f"{w}#{i}"] = dd
    doms = set(nodes.values())
    empty += (not doms)
    cands = [d for d in D if all(e in sees[d] for e in doms)]
    low = [d for d in cands if not any(e != d and d in sees[e] and e in cands for e in cands)]
    # 最下: 候補のうち、他の候補から見られない（他の候補が、自分を見ない）ものでなく、他の候補を見ない中で最も下のもの
    low = [d for d in cands if not any(e != d and e in sees[d] for e in cands)]
    if all(e in sees[actual] for e in doms):
        layered_ok += 1
    unres = sorted(w for w in words if w not in nodes and f"{w}#0" not in nodes and not w.startswith("var") and w not in ("true", "false"))
    for w in unres:
        unresolved[w] += 1
    if not doms:
        kind = "e_参照する語が解決されない"
    elif len(low) == 1 and low[0] == actual:
        kind = "a_一致"
    elif len(low) == 1 and actual in cands:
        kind = "b_実際が最下より上"
    elif len(low) > 1:
        kind = "c_最下が複数"
    else:
        kind = "d_該当なし"
    cnt[kind] += 1
    by_dom[actual][kind] += 1
    if len(ex[kind]) < 5:
        ex[kind].append({"law": lid, "actual": actual, "low": low, "doms": sorted(doms)})
order = ["signature", "ontology", "syntax", "runtime", "std", "ja_basic", "en_basic"]
edges = sorted((order.index(d), order.index(u)) for d in D for u in D[d]["uses"])
lean_edges = sorted([(1, 0), (2, 1), (3, 2), (4, 2), (5, 2), (5, 4), (6, 2), (6, 4)])
res = {"uses_edges_match_Domains_lean": edges == lean_edges, "uses_edges": edges, "laws": len(O["laws"]), "counts": dict(cnt), "by_actual_domain": {d: dict(c) for d, c in by_dom.items()}, "layered_ok": layered_ok, "laws_without_resolved_words": empty, "unresolved_words_top": unresolved.most_common(15), "unresolved_r_prefix": sum(v for w, v in unresolved.items() if w.startswith("r_")), "unresolved_total": sum(unresolved.values()), "examples": ex,
       "sees": {d: sorted(s) for d, s in sees.items()}}
Path(__file__).resolve().parent.joinpath("results", "placement.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps({k: res[k] for k in ("laws", "counts", "by_actual_domain", "layered_ok", "laws_without_resolved_words", "unresolved_words_top", "unresolved_r_prefix", "unresolved_total")}, ensure_ascii=False))
for k, v in ex.items():
    print(k, v[:3])
