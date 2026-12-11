#!/usr/bin/env python3
"""全リテラルの A(u)（README.md の手順）。"""
import sys, os, json, collections, itertools, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "primitive_ambiguity"))
import run as R
import networkx as nx

R.TIMEOUT = 30
O, PRIM, short, VARS = R.O, R.PRIM, R.short, R.VARS


def build_fixed():
    """範囲 D の構造グラフ。原始リテラルは、名前を付けた固定の頂点。"""
    b = R.build("D")
    for (kind, name), v in list(b.names.items()) if False else []:
        pass
    for key, v in b.names.items():
        if key[0] == "P":
            b.G.nodes[v]["l"] = "PF:" + key[1]
    return b


def kinds():
    out = {}
    roots = {"any", "continuant", "occurrent"}
    for k in O["nodes"]:
        s = short(k)
        if s not in roots:
            out[s] = "ノード"
    for k, v in O["individuals"].items():
        s = short(k)
        if s in VARS or s in PRIM:
            continue
        out[s] = "個体: " + short(str(v.get("is", "")))
    return out


def main():
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    b = build_fixed()
    G = b.G
    K = kinds()
    verts = {n: b.names[("D", n)] for n in K if ("D", n) in b.names}
    missing = [n for n in K if n not in verts]
    base = {v: G.nodes[v]["l"] for v in G}
    col = R.refine(G, base)
    groups = collections.defaultdict(list)
    for n, v in verts.items():
        groups[(K[n], col[v])].append(n)
    res = collections.OrderedDict()
    allk = collections.Counter(K[n] for n in verts)
    for kd in allk:
        res[kd] = {"literals": allk[kd], "candidate_groups": 0, "same_groups": [], "differ_after_marking": 0, "timeouts": []}
    for (kd, c), names in groups.items():
        if len(names) < 2:
            continue
        res[kd]["candidate_groups"] += 1
        hs = collections.defaultdict(list)
        for n in names:
            lab = dict(base)
            lab[verts[n]] += "*"
            hs[R.hist(R.refine(G, lab))].append(n)
        for h, sub in hs.items():
            if len(sub) < 2:
                res[kd]["differ_after_marking"] += len(sub)
                continue
            rep = sub[0]
            same = [rep]
            for n in sub[1:]:
                Gp, Gq = G.copy(), G.copy()
                Gp.nodes[verts[rep]]["l"] += "*"
                Gq.nodes[verts[n]]["l"] += "*"
                r = R.iso(Gp, Gq)
                if r is True:
                    same.append(n)
                elif r is None:
                    res[kd]["timeouts"].append([rep, n])
            if len(same) > 1:
                res[kd]["same_groups"].append(same)
        print(kd, allk[kd], res[kd]["candidate_groups"], len(res[kd]["same_groups"]), len(res[kd]["timeouts"]), flush=True)
    out = {"vertices": G.number_of_nodes(), "edges": G.number_of_edges(), "missing": missing, "kinds": res}
    json.dump(out, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
    lines = ["| 種別 | リテラル数 | 色が同じ集まり（2つ以上） | 名前だけが違う組（A > 1） | その組に入るリテラル数 | 判定できなかった組 |", "|---|---|---|---|---|---|"]
    for kd, r in res.items():
        lines.append(f"| {kd} | {r['literals']} | {r['candidate_groups']} | {len(r['same_groups'])} | {sum(len(g) for g in r['same_groups'])} | {len(r['timeouts'])} |")
    open(os.path.join(HERE, "results", "table.md"), "w").write("\n".join(lines))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
