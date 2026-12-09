"""実験L 手順2〜4: 検出・併合・代入可能性の不足を数え、results.md の表を作る。
使い方: python analyze.py <作業ディレクトリ> <出力する md>
作業ディレクトリに、段ごとの world_<段>.json、res_<段>.json（元の世界を Lean で閉じた結果）、
res_<段>_merged.json（併合した世界を Lean で閉じた結果）がある。"""
import collections
import json
import sys
from pathlib import Path

D = Path(sys.argv[1])
md = ["# 実験L 結果（自動生成）\n"]
for stage in ("base", "d0", "d1"):
    W = json.load(open(D / f"world_{stage}.json"))
    res = json.load(open(D / f"res_{stage}.json"))
    resm = json.load(open(D / f"res_{stage}_merged.json"))
    resd = json.load(open(D / f"res_{stage}_deep.json"))
    Dw = json.load(open(D / f"world_{stage}_deep.json"))
    Wb = json.load(open(D / "world_base.json"))
    rb = json.load(open(D / "res_base.json"))
    B = {(Wb["rels"][f[0]], *[Wb["elems"][x] for x in f[1:]]) for f in rb["facts"]}
    X = {(Dw["rels"][f[0]], *[Dw["elems"][x] for x in f[1:]]) for f in resd["facts"]}
    extra = collections.Counter(f[0] for f in X - B)
    rels, elems = W["rels"], W["elems"]
    ix = {e: i for i, e in enumerate(elems)}
    viol = collections.Counter(v["law"] for v in res["g3"])
    violm = collections.Counter(v["law"] for v in resm["g3"])
    M = res.get("facts") or W["py"]
    nM, nMm = len(M), len(resm.get("facts") or [])
    # 検出: 別名の組のうち、求める法則の違反に現れた組
    pairs = [(ix[a], ix[b]) for a, b in W["alias_pairs"] if a in ix and b in ix]
    flagged_tc = {frozenset(p) for p in W["one_name_pairs"]}
    nflag_tc = sum(1 for a, b in W["alias_pairs"] if frozenset({a.split(".")[-1], b.split(".")[-1]}) in flagged_tc)
    flagged = collections.defaultdict(set)
    for v in res["g3"]:
        bind = set(v["b"])
        for a, b in pairs:
            if a in bind and b in bind:
                flagged[v["law"]].add((a, b))
    any_flag = set().union(*flagged.values()) if flagged else set()
    # 代入可能性の不足: 類の各要素対 (x,y) について、x を含む文の x を y に置き換えた文が M に無い数
    Mset = {tuple(f) for f in M}
    byel = collections.defaultdict(list)
    for f in M:
        for x in set(f[1:]):
            byel[x].append(f)
    deficit, per_rel, npair = 0, collections.Counter(), 0
    for cls in W["classes"]:
        ids = [ix[n] for n in cls if n in ix]
        for x in ids:
            for y in ids:
                if x == y:
                    continue
                npair += 1
                for f in byel.get(x, []):
                    g = (f[0], *[y if t == x else t for t in f[1:]])
                    if g not in Mset:
                        deficit += 1
                        per_rel[rels[f[0]]] += 1
    md += [f"## 段 {stage}",
           f"- 要素 {len(elems)}、種 {len(W['seed'])} 文、M {len(M)} 文。別名の組 {len(pairs)}、構造の類（2つ以上の名前を持つ）{len(W['classes'])}。型検査器の誤り {len(W['tc_errors'])} 件。",
           f"- 検出: 型検査器が `one_name` の違反として出した別名の組 {nflag_tc}。Lean の求める法則の違反の総数 {sum(viol.values())}、法則ごと {dict(viol)}。別名の組のうち、求める法則の違反に現れた組: いずれかの法則で {len(any_flag)}、法則ごと { {k: len(v) for k, v in flagged.items()} }。",
           f"- 併合: 併合後の求める法則の違反の総数 {sum(violm.values())}、法則ごと {dict(violm)}。併合後の M の文の数 {nMm}（併合前 {len(M)}）。",
           f"- 併合（式を値に持つ要素の中の名前も置き換える場合）: 求める法則の違反の総数 {sum(1 for _ in resd['g3'])}、M の文の数 {len(X)}。base の M にだけある文 {len(B - X)}、この M にだけある文 {sum(extra.values())}（関係別 {dict(extra)}）。",
           f"- 代入可能性の不足: 類の中の順序つき対 {npair} について、{deficit} 文が M に無い。関係別（上位8）: {dict(per_rel.most_common(8))}", ""]
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md) + "\n")
print("\n".join(md))
