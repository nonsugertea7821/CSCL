#!/usr/bin/env python3
"""リテラルの曖昧度 M1〜M4（README.md の手順）。"""
import sys, json, os, collections, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl", "bootstrap", "type_checker"))
import type_checker as T

O = T.load(T.root_name())
LAWS = O["laws"]
HEADS = ("assume", "derive", "require", "govern")
ROLE = {"derive": "derivation_law", "require": "constraint_law", "govern": "governing_law"}
DISPLAY_SP = {"law": "法則", "derivation_law": "導出の法則", "constraint_law": "制約の法則", "governing_law": "統制の法則"}


def short(x):
    return x.split(".")[-1] if isinstance(x, str) else x


def head_of(k):
    for h in ("govern", "require", "derive"):
        if LAWS[k][h]:
            return h
    return "assume"


def shape(k):
    return tuple(bool(LAWS[k][h]) for h in HEADS)


def base_literals():
    """(名前, 種別, 直接の上位, 表示)"""
    out = []
    for k, n in O["nodes"].items():
        if n.get("extends"):
            par = short(n["extends"] if isinstance(n["extends"], str) else n["extends"][0])
        elif n.get("form"):
            par = "(位置)"
        elif n.get("of"):
            par = "(限定)"
        else:
            par = "(最上位)"
        out.append([short(k), "node", par, n.get("display", "")])
    for k, n in O["base"].items():
        out.append([k, "base", "(基礎の関係)", n.get("display", "")])
    for k, n in O["axes"].items():
        out.append([k, "axis", "(軸)", n.get("display", "")])
    for k, n in O["individuals"].items():
        out.append([k, "individual", short(n.get("is", "")), n.get("display", "")])
    return out


def scheme(name):
    L = base_literals()
    laws = set(LAWS)
    if name == "S0":
        return L
    ren = {}
    if name == "S158":
        ren = {"laws": "axiom", "refer_from_laws": "refer_from_axiom"}
    if name == "SP":
        ren = {"laws": "law", "refer_from_laws": "refer_from_law", "rule_word": "law_word"}
    out = []
    for nm, cat, par, disp in L:
        if name == "SP" and nm in ("law_rule", "law_given") and cat == "node":
            continue
        if name == "SP" and nm == "law" and cat == "node":
            pass
        par2 = ren.get(par, par)
        if name == "SP" and cat == "individual" and nm in laws:
            par2 = ROLE.get(head_of(nm), "law")
            if head_of(nm) == "assume":
                par2 = "law"
        if name == "SP" and cat == "node" and par in ("law_rule", "law_given"):
            par2 = "law"
        out.append([ren.get(nm, nm), cat, par2, disp])
    if name == "SP":
        for nm in ("derivation_law", "constraint_law", "governing_law"):
            out.append([nm, "node", "law", DISPLAY_SP[nm]])
    return out


def m1(L):
    d = collections.defaultdict(list)
    for nm, cat, par, disp in L:
        for t in nm.split("_"):
            d[t].append((nm, par))
    return {t: {"n": len({x[0] for x in v}), "p": len({x[1] for x in v})} for t, v in d.items()}, d


def m2(L):
    g = collections.defaultdict(set)
    for nm, cat, par, disp in L:
        if disp:
            g[disp].add(nm)
    groups = {k: sorted(v) for k, v in g.items() if len(v) > 1}
    pairs = sum(len(v) * (len(v) - 1) // 2 for v in groups.values())
    return {"pairs": pairs, "groups": groups}


def m3(name):
    res = {}
    allk = list(LAWS)
    if name in ("S0", "S158"):
        top = "laws" if name == "S0" else "axiom"
        res[top] = len({shape(k) for k in allk})
        for kind in ("law_rule", "law_given"):
            res[kind] = len({shape(k) for k in allk if LAWS[k]["kind"] == kind})
    else:
        res["law"] = len({shape(k) for k in allk})
        for h, nm in ROLE.items():
            ks = [k for k in allk if head_of(k) == h]
            res[nm] = len({shape(k) for k in ks})
        res["(assume のみ: 割り当てなし)"] = len([k for k in allk if head_of(k) == "assume"])
    res["_count"] = {}
    if name in ("S0", "S158"):
        for kind in ("law_rule", "law_given"):
            res["_count"][kind] = collections.Counter(head_of(k) for k in allk if LAWS[k]["kind"] == kind)
    else:
        for h, nm in ROLE.items():
            res["_count"][nm] = sum(1 for k in allk if head_of(k) == h)
    return res


def m4(tokens):
    nd = os.path.join(HERE, "results", "tmp", "nltk_data")
    import nltk
    nltk.data.path.insert(0, nd)
    from nltk.corpus import wordnet as wn
    try:
        wn.ensure_loaded()
    except Exception as e:
        print("WordNet を読めない:", e)
        return None
    return {t: len(wn.synsets(t)) for t in tokens}


def main():
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    FOCAL = ["rule", "law", "given", "axiom", "theorem", "constraint", "derivation", "governing", "word", "laws", "relation", "check", "kind"]
    summary = {"n_literals": {}, "m1": {}, "m2": {}, "m3": {}, "m4": {}}
    toks_all = set()
    sch = {}
    for s in ("S0", "S158", "SP"):
        L = scheme(s)
        sch[s] = L
        M1, D = m1(L)
        toks_all |= set(M1)
        summary["n_literals"][s] = len(L)
        top = sorted(((t, v) for t, v in M1.items() if v["n"] >= 2), key=lambda x: (-x[1]["p"], -x[1]["n"], x[0]))
        summary["m1"][s] = {"focal": {t: M1.get(t) for t in FOCAL}, "top": top[:25], "tokens_n2": len(top)}
        summary["m1"][s]["focal_parents"] = {t: sorted({p for _, p in D.get(t, [])}) for t in FOCAL}
        summary["m1"][s]["focal_literals"] = {t: sorted({n for n, _ in D.get(t, [])}) for t in FOCAL}
        summary["m2"][s] = m2(L)
        summary["m3"][s] = m3(s)
    toks_all |= set(FOCAL)   # 手順の変更: 注目する語はリテラルにない語（theorem など）も M4 を引く
    w = m4(sorted(toks_all))
    summary["m4"] = w
    json.dump(summary, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1, default=str)
    out = []
    for s in ("S0", "S158", "SP"):
        out.append(f"## {s}（リテラル {summary['n_literals'][s]}）\n")
        out.append("M1 注目する語: n=その語を含むリテラルの数、p=直接の上位の異なる数、M4=WordNet の語義数\n")
        out.append("| 語 | n | p | M4 |\n|---|---|---|---|")
        for t in FOCAL:
            v = summary["m1"][s]["focal"][t]
            out.append(f"| {t} | {v['n'] if v else 0} | {v['p'] if v else 0} | {w.get(t) if w else '-'} |")
        out.append("")
        out.append(f"M2 表示の衝突する組の数: {summary['m2'][s]['pairs']}（グループ {len(summary['m2'][s]['groups'])}）\n")
        out.append(f"M3 内容の種類数: {json.dumps({k: v for k, v in summary['m3'][s].items() if k != '_count'}, ensure_ascii=False)}\n")
    open(os.path.join(HERE, "results", "table_all.md"), "w").write("\n".join(out))
    print("\n".join(out))


if __name__ == "__main__":
    main()
