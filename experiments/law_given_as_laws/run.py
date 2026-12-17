"""#228 law_given 5 本を案 A・B・C の書き方で法則として書く実験。手順は README。
使い方: python3 experiments/law_given_as_laws/run.py same_census
  same_census: 手順 1 の準備。この世界（型検査器の syntax_facts）を、元の評価で閉じたとき、`same` の文が何件あり、
               名前の違う組が何件あるかを数える（unique_names の意味が効く範囲の測定）。
"""
import contextlib
import copy
import io
import json
import os
import sys
import time
from pathlib import Path

if len(sys.argv) > 1 and sys.argv[1] in ("equiv_worlds", "equiv_merge", "equiv_merge2", "equiv_merge3"):   # 構造の類の規則を足した範囲（cscl.sig_class.yaml）で読む
    os.environ["CSCL_CONFIG"] = "cscl.sig_class.yaml"

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "cscl/bootstrap/type_checker"), str(ROOT / "cscl/bootstrap/runtime")]
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc


def closed_world():
    """型検査器と同じ世界を、元の評価（same の前提は名前が同じこと）で閉じる。"""
    with contextlib.redirect_stdout(io.StringIO()):
        T, O, Dm = tc.build()
    V = tc.variables(T.O)
    rules = tc.law_rules(T.O)
    F = tc.Facts(T.syntax_facts())
    base = {rel: len(xs) for rel, xs in F.by.items()}
    viol = tc.evaluate(rules, F, V)
    return T, rules, F, base, viol


def same_census():
    T, rules, F, base, viol = closed_world()
    same = F.by.get("same", set())
    refl = {xs for xs in same if len(xs) == 2 and xs[0] == xs[1]}
    out = {
        "law_rule": len(rules),
        "facts_before": sum(base.values()),
        "facts_after": sum(len(v) for v in F.by.values()),
        "violations": len(viol),
        "same_before": base.get("same", 0),
        "same_after": len(same),
        "same_reflexive": len(refl),
        "same_distinct_names": len(same) - len(refl),
        "same_distinct_sample": sorted(xs for xs in same if xs[0] != xs[1])[:10],
        "laws_with_same_in_assume": sorted(lid for lid, l in rules if any(tc.atom(f)[1] == "same" for f in l["assume"])),
        "laws_with_same_in_derive": sorted(lid for lid, l in rules if any(tc.atom(f)[1] == "same" for f in l["derive"])),
        "laws_with_same_in_require": sorted(lid for lid, l in rules if any(tc.atom(f)[1] == "same" for f in l["require"])),
    }
    print(json.dumps(out, ensure_ascii=False, indent=1))
    return out


def rename_same(rules, new="same_r"):
    """法則の前提・導く文・求める文の `same` を、ふつうの関係 same_r に替えた写し（same の文を引く読み）。"""
    import copy
    out = []
    for lid, l in rules:
        l2 = copy.deepcopy(l)
        for part in ("assume", "derive", "require"):
            for f in l2[part]:
                if isinstance(f, dict) and f.get("is") == "same":
                    f["is"] = new
        out.append((lid, l2))
    return out


def reflexive_rules(F, rels, var_x="var1", var_y="var2"):
    """同じ世界に現れる各関係 r について、r(x,y) → same_r(x,x) ∧ same_r(y,y)（引数が 1 つの関係は r(x) → same_r(x,x)）。"""
    out = []
    for rel in sorted(rels):
        ar = len(next(iter(F.by[rel])))
        if ar == 1:
            out.append((f"refl_{rel}", {"assume": [{"is": rel, "from": var_x}], "derive": [{"is": "same_r", "from": var_x, "to": var_x}], "require": []}))
        elif ar == 2:
            out.append((f"refl_{rel}", {"assume": [{"is": rel, "from": var_x, "to": var_y}],
                                       "derive": [{"is": "same_r", "from": var_x, "to": var_x}, {"is": "same_r", "from": var_y, "to": var_y}], "require": []}))
    return out


def equiv_same():
    """unique_names（前提の same は名前が同じこと）を、same の文を引く読みに替えたとき、元と同じ結果になるか。
    V0 元（型検査器の評価）、V1 same_r を引く読み（反射の文は exists_self_same だけ）、V2 V1 に、各関係に反射の規則を足した形、V3 V2 から self_same_exists を除いた形。"""
    T, rules, F0, base, viol0 = closed_world()
    V = tc.variables(T.O)
    keep = lambda F: {r: set(xs) for r, xs in F.by.items() if r != "same"}
    orig = keep(F0)
    res = {"V0": {"laws": len(rules), "facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0)}}
    for name, extra in (("V1", False), ("V2", True), ("V3", True)):
        rs = rename_same(rules)
        if name == "V3":   # V2 から、元の評価で一度も当たらない法則 self_same_exists を除いた形
            rs = [(lid, l) for lid, l in rs if lid != "self_same_exists"]
        facts = tc.Facts(T.syntax_facts())
        if extra:
            rels = {r for r in facts.by if r != "same_r" and facts.by[r]}
            rs = rs + reflexive_rules(facts, rels)
        viol = tc.evaluate(rs, facts, V)
        got = {("same" if r == "same_r" else r): set(xs) for r, xs in facts.by.items()}
        got_other = {r: xs for r, xs in got.items() if r != "same"}
        diff = {r: (len(orig.get(r, set()) - got_other.get(r, set())), len(got_other.get(r, set()) - orig.get(r, set())))
                for r in set(orig) | set(got_other) if orig.get(r, set()) != got_other.get(r, set())}
        vset0 = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol0}
        vset = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol}
        res[name] = {"laws": len(rs), "facts": sum(len(v) for v in facts.by.values()), "violations": len(viol),
                     "same_facts": len(got.get("same", ())), "relations_differ": len(diff),
                     "diff_sample(missing_in_variant,extra_in_variant)": dict(sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:8]),
                     "violations_only_variant": len(vset - vset0), "violations_only_original": len(vset0 - vset)}
    print(json.dumps(res, ensure_ascii=False, indent=1))
    return res


def encode_input(T, path, enum_cands=False):
    """実行の記録（yaml）を、案 B・C の事実の形（laws_bc.py）にする。(事実の一覧, 歩みの記録の順, 候補の記録の一覧) を返す。"""
    import itertools
    import yaml
    import runtime as rt
    run = yaml.safe_load(Path(path).read_text(encoding="utf-8"))
    m = rt.Machine(T, run, Path(path).name, "closed_world")
    facts, structs = [], set()

    def sk(rel, args):
        return ("sk", rel, *args) if len(args) == 2 else ("sk1", rel, *args)

    def add_fact(s, rel, args):
        f = sk(rel, args)
        facts.extend([("st", s, f), ("fv", f, rel), ("fa", f, len(args)), ("ff", f, args[0])] + ([("ft", f, args[1])] if len(args) == 2 else []))

    def verb_struct(vid):
        x = vid
        while x in T.N and "pre" not in T.N[x]:
            x = T.up(x)
        if x in structs:
            return
        structs.add(x)
        for part, pre, po in (("pre", "pre_atom", "pa"), ("post", "post_atom", "po")):
            for i, a in enumerate(T.N[x].get(part) or []):
                k = (x, part, i)
                facts.extend([(pre, vid, k), (po + "_rel", k, a["is"]), (po + "_ar", k, 2 if "to" in a else 1), (po + "_from", k, a["from"]),
                              ((po + "_neg") if a.get("neg") else (po + "_pos"), k)])
                if "to" in a:
                    facts.append((po + "_to", k, a["to"]))

    for f in run.get("facts") or []:
        rd, rel, args = rt.fact(f, T)
        if rd is True:
            add_fact("s0", rel, args)
    steps = []
    for i, st in enumerate(run.get("steps") or []):
        vid, b = st["is"], {k: v for k, v in st.items() if k != "is"}
        r = ("r", i)
        verb_struct(vid)
        facts.extend([("at", r, f"s{i}"), ("next", r, f"s{i+1}"), ("sv", r, vid)] + [("bd", r, pos, ind) for pos, ind in b.items()])
        steps.append(r)
    last = f"s{len(steps)}"
    cands = []
    facts.append(("final", last))
    for vid, n in T.N.items():
        if "pre" not in n:
            continue
        poss = ["from", "to"] + (["new"] if any("new" in tc.atom(f)[2] for f in n["pre"] + n.get("post", [])) else [])
        if enum_cands:   # 候補の束縛は法則（laws_bc.G10）が列挙する。ここでは語彙の事実だけ与える
            verb_struct(vid)
            facts.extend([("vend_from", vid, T.end(vid, "from")), ("vend_to", vid, T.end(vid, "to"))])
            facts.append(("vnew", vid, T.spot_type(vid, "new")) if "new" in poss else ("vplain", vid))
            continue
        for combo in itertools.permutations(m.ind, len(poss)):
            b = dict(zip(poss, combo))
            if m.bind(vid, b)[0] is None:
                continue
            r = ("c", vid, combo)
            verb_struct(vid)
            facts.extend([("at", r, last), ("sv", r, vid), ("cand", r, last)] + [("bd", r, pos, ind) for pos, ind in b.items()])
            cands.append(r)
    # 語彙の事実（群 9 が読む）: 種類の上位、概念の限定の文、動詞の関係、個体の種類、動詞の位置の種類
    for k, n in T.N.items():
        p = T.up(k)
        if p is not None:
            facts.append(("up", k, p))
        isa_ups = T.parents(k) if "extends" in n else ([T.spot_type(*n["form"])] if "form" in n else [])   # T.is_a と同じ上位
        facts.extend(("par", k, q) for q in isa_ups if q)
        if "of" not in n:
            for i, mm in enumerate(n.get("mod") or []):
                if isinstance(mm, dict) and not mm.get("neg") and (mm.get("of") or [None, None])[1] == "from" and "with" in mm:
                    facts.extend([("mod_k", (k, i), k), ("mod_of", (k, i), mm["of"][0]), ("mod_with", (k, i), mm["with"])])
        for h in n.get("holds") or []:
            if isinstance(h, dict) and h.get("from") == "from" and h.get("to") == "to":
                facts.append(("holds_rel", k, h["is"]))
    facts.extend(("indk", i, kd) for i, kd in m.ind.items())
    for st in run.get("steps") or []:
        for pos in [x for x in st if x != "is"]:
            facts.append(("spot", st["is"], pos, T.spot_type(st["is"], pos)))
    if "halted" in run:
        facts.append(("halted_claim", last, "yes" if run["halted"] else "no"))
    return facts, steps, cands, run


def inputs_laws():
    """手順 3（unique_names・step・frame・halt）: 入力 7 件に、案 B・C の形の法則を当てて、実行の検査と同じ誤りの組になるか。
    対照: 法則を 1 つの群から外した形（frame を外す、pre の破れを外す、反射の規則を外す、halt の誤りを外す）で、誤りの組が変わるか。"""
    import glob
    import laws_bc
    import mini
    with contextlib.redirect_stdout(io.StringIO()):
        O = tc.load(tc.root_name())
        for _, name in tc.register_domains(O):
            tc.merge_domain(name, O)
        T = tc.Ontology(O)
    import runtime as rt
    controls = {"main": set(), "no_frame": {"frame"}, "no_pre_fail": {"pf_pos2", "pf_neg2", "pf_pos1", "pf_neg1"},
                "no_refl": {"refl_from", "refl_to"}, "no_halt": {"halt_true_wrong", "halt_false_wrong"}, "no_nearest": {"dom"}, "no_conf_bad": {"bad_pos", "bad_other"}}
    res = {"rules": {g: len(rs) for g, rs in laws_bc.GROUPS}, "rules_total": sum(len(rs) for _, rs in laws_bc.GROUPS),
           "sentences_total": sum(len(prem) + len(heads) for _, rs in laws_bc.GROUPS for _, prem, heads in rs), "controls": {}}
    for cname, drop in controls.items():
        out = {}
        for path in sorted(glob.glob(str(Path(__file__).resolve().parent / "inputs" / "*.yaml"))):
            facts, steps, cands, run = encode_input(T, path)
            w = mini.World(facts)
            t0 = time.time()
            keep = lambda g: [r for r in g if r[0] not in drop]
            for r in steps:   # 時点の順に 1 歩ずつ。否定は、前の群・前の時点の結果だけを見る
                for g in (laws_bc.G1, laws_bc.G2, laws_bc.G8P, laws_bc.G8A, laws_bc.G8B, laws_bc.G9A, laws_bc.G9B, laws_bc.G9C, laws_bc.G9D, laws_bc.G3, laws_bc.G4, laws_bc.G5):
                    mini.close(keep(g), w)
            for g in (laws_bc.G1, laws_bc.G2, laws_bc.G3, laws_bc.G6, laws_bc.G7):
                mini.close(keep(g), w)
            last = f"s{len(steps)}"
            errs = [("step", r) for r in steps if w.has(("pre_fail", r))]
            errs += [("halt", s) for (_, s) in w.rel.get("halt_err", ())]
            errs += [("no_confusion", (rr, P)) for (_, rr, P) in w.rel.get("conf", ())]
            errs += [("no_confusion_R", (rr, P, R, kk)) for (_, rr, P, R, kk) in w.rel.get("confR", ())]
            errs += [("unique_names/part_antisymmetric", (x, y)) for (_, _, x, y) in w.rel.get("viol", ())]
            for f in run.get("expect") or []:   # 最後の状態で成り立つこと（実行の検査の expect と同じ読み）
                rd, rel, args = rt.fact(f, T)
                held = w.has(("holds", last, rel, *args)) if len(args) == 2 else w.has(("holds1", last, rel, *args))
                if rd is True and not held:
                    errs.append(("expect", (rel, args)))
            out[Path(path).name] = {"errors": [f"{k}:{v}" for k, v in sorted(errs, key=str)], "facts_closed": w.n, "seconds": round(time.time() - t0, 2)}
        res["controls"][cname] = out
        print(cname, {k: v["errors"] for k, v in out.items() if v["errors"]}, flush=True)
    return res


def inputs_laws_a():
    """#259 の 3（README 追加 13）: 案 A の形（laws_a）で、入力 8 件・対照 7 つの誤りの組を、案 B・C（inputs_laws の main）と比べる。"""
    import glob
    import laws_a
    import laws_bc
    import mini
    with contextlib.redirect_stdout(io.StringIO()):
        O = tc.load(tc.root_name())
        for _, name in tc.register_domains(O):
            tc.merge_domain(name, O)
        T = tc.Ontology(O)
    import runtime as rt
    controls = {"main": set(), "no_frame": {"frame2", "frame1"}, "no_pre_fail": {"pf_pos2", "pf_neg2", "pf_pos1", "pf_neg1"},
                "no_refl": {"refl_from", "refl_to", "refl_from1"}, "no_halt": {"halt_true_wrong", "halt_false_wrong"}, "no_nearest": {"dom"}, "no_conf_bad": {"bad_pos", "bad_other"}}
    def stats(groups):
        rs = [r for _, g in groups for r in g]
        terms = lambda a: len(a) - 1
        return {"rules": len(rs), "sentences": sum(len(p) + len(h) for _, p, h in rs), "max_arity": max(len(a) for _, p, h in rs for a in p + h if a[0] != "not"),
                "heads_with_new_term": sum(1 for _, p, h in rs if any(isinstance(x, tuple) for a in h for x in a[1:]))}
    res = {"stats_BC": stats(laws_bc.GROUPS), "stats_A": stats(laws_a.GROUPS), "stats_by_group_BC": {g: stats([(g, rs)]) for g, rs in laws_bc.GROUPS},
           "stats_by_group_A": {g: stats([(g, rs)]) for g, rs in laws_a.GROUPS}, "controls": {}}
    for cname, drop in controls.items():
        out = {}
        for path in sorted(glob.glob(str(Path(__file__).resolve().parent / "inputs" / "*.yaml"))):
            facts, steps, cands, run = encode_input(T, path)
            conv = []
            for f in facts:   # 文の個体 → holds・holds1 の事実（入力の符号化）
                if f[0] == "st":
                    sk = f[2]
                    conv.append(("holds", f[1], sk[1], sk[2], sk[3]) if sk[0] == "sk" else ("holds1", f[1], sk[1], sk[2]))
                elif f[0] not in ("fv", "fa", "ff", "ft"):
                    conv.append(f)
            w = mini.World(conv)
            t0 = time.time()
            keep = lambda g: [r for r in g if r[0] not in drop]
            for r in steps:
                for g in (laws_a.GA1, laws_bc.G2, laws_bc.G8P, laws_bc.G8A, laws_bc.G8B, laws_bc.G9A, laws_bc.G9B, laws_bc.G9C, laws_bc.G9D, laws_bc.G3, laws_a.GA4, laws_a.GA5):
                    mini.close(keep(g), w)
            for g in (laws_a.GA1, laws_bc.G2, laws_bc.G3, laws_bc.G6, laws_bc.G7):
                mini.close(keep(g), w)
            last = f"s{len(steps)}"
            errs = [("step", r) for r in steps if w.has(("pre_fail", r))]
            errs += [("halt", s) for (_, s) in w.rel.get("halt_err", ())]
            errs += [("no_confusion", (rr, P)) for (_, rr, P) in w.rel.get("conf", ())]
            errs += [("no_confusion_R", (rr, P, R, kk)) for (_, rr, P, R, kk) in w.rel.get("confR", ())]
            errs += [("unique_names/part_antisymmetric", (x, y)) for (_, _, x, y) in w.rel.get("viol", ())]
            for f in run.get("expect") or []:
                rd, rel, args = rt.fact(f, T)
                held = w.has(("holds", last, rel, *args)) if len(args) == 2 else w.has(("holds1", last, rel, *args))
                if rd is True and not held:
                    errs.append(("expect", (rel, args)))
            out[Path(path).name] = {"errors": [f"{k}:{v}" for k, v in sorted(errs, key=str)], "facts_closed": w.n, "seconds": round(time.time() - t0, 2)}
        res["controls"][cname] = out
        print(cname, {k: v["errors"] for k, v in out.items() if v["errors"]}, flush=True)
    return res


def run_bc(T, path):
    """案 B・C（mini）で、入力を最後まで当て、(最後の時点の文の集合 {(R, x, y) / (R, x)}、pre が破れた歩みの集合) を返す。"""
    import laws_bc
    import mini
    facts, steps, cands, run = encode_input(T, path)
    # 歩みの文（at・next・sv・bd）は、その歩みの番になるまで世界に入れない（否定の前提が、前の歩みの結果を見てから評価されるように。README 追加 14 の手順の記録）
    later = {r: [f for f in facts if f[0] in ("at", "next", "sv", "bd") and f[1] == r] for r in steps}
    held_back = {f for fs in list(later.values())[1:] for f in fs}
    w = mini.World([f for f in facts if f not in held_back])
    for i, r in enumerate(steps):
        if i:
            for f in later[r]:
                w.add(f)
        for g in (laws_bc.G1, laws_bc.G2, laws_bc.G3, laws_bc.G4, laws_bc.G5):
            mini.close(g, w)
    mini.close(laws_bc.G1, w)   # 最後の時点の文を読む
    last = f"s{len(steps)}"
    held = {(R, x, y) for (_, s, R, x, y) in w.rel.get("holds", ()) if s == last} | {(R, x) for (_, s, R, x) in w.rel.get("holds1", ()) if s == last}
    return held, {r for r in steps if w.has(("pre_fail", r))}


def to_binary(facts, steps, T):
    """案 B・C の事実を、2 項だけ・関係名が定数の形の事実にする（README 追加 14 の事前に置く個体）。(事実の一覧, 個体の一覧) を返す。"""
    out, inds = [], sorted({f[3] for f in facts if f[0] == "bd"} | {f[1] for f in facts if f[0] == "indk"})
    rels, verbs = set(), {}
    for f in facts:
        k = f[0]
        if k in ("pre_atom", "post_atom"):
            verbs.setdefault(f[1], {"pre": [], "post": []})["pre" if k == "pre_atom" else "post"].append(f[2])
        if k in ("pa_ar", "po_ar"):
            pass
    ar = {f[1]: f[2] for f in facts if f[0] in ("pa_ar", "po_ar")}
    rel = {f[1]: f[2] for f in facts if f[0] in ("pa_rel", "po_rel")}
    for f in facts:
        k = f[0]
        if k in ("pa_rel", "po_rel", "pa_ar", "po_ar", "pa_from", "pa_to", "po_from", "po_to"):
            out.append((k, (f[1], f[2])))
        elif k in ("pa_pos", "pa_neg", "po_pos", "po_neg"):
            out.append((k, (f[1],)))
        elif k == "bd":
            out.append((f"bd_{f[2]}", (f[1], f[3])))
        elif k in ("at", "next"):
            out.append((k, (f[1], f[2])))
    for r in steps:
        v = next(f[2] for f in facts if f[0] == "sv" and f[1] == r)
        for kk in [f[2] for f in facts if f[0] == "pre_atom" and f[1] == v]:
            i = ("i", r, kk)
            out += [("i_step", (i, r)), ("i_atom", (i, kk))]
        for kk in [f[2] for f in facts if f[0] == "post_atom" and f[1] == v]:
            j = ("j", r, kk)
            out += [("j_step", (j, r)), ("j_atom", (j, kk))]
    used = {(rel[k], ar[k]) for k in ar}
    for f in facts:
        if f[0] == "st":
            sk = f[2]
            used.add((sk[1], 2 if sk[0] == "sk" else 1))
    for R, a in sorted(used):
        for x in inds:
            if a == 1:
                F = ("F1", R, x)
                out += [("f1v", (F, R)), ("f1f", (F, x))]
            else:
                for y in inds:
                    F = ("F", R, x, y)
                    out += [("fv", (F, R)), ("ff", (F, x)), ("ft", (F, y))]
    return out, inds


def stage2():
    """#259 の 4（README 追加 14）: 形 T・形 U の規則を型検査器の strata・evaluate に通す。"""
    import glob
    import laws_bin as LB
    with contextlib.redirect_stdout(io.StringIO()):
        O = tc.load(tc.root_name())
        for _, name in tc.register_domains(O):
            tc.merge_domain(name, O)
        T = tc.Ontology(O)
    res = {"sizes": {}, "inputs": {}}
    cnt = lambda rs: {"rules": len(rs), "sentences": sum(len(l["assume"]) + len(l["derive"]) for _, l in rs), "max_arity": 2}
    rT = LB.form_T()
    st, bad = tc.strata(rT)
    res["sizes"]["T"] = cnt(rT)
    res["T_strata"] = {"cyclic_relations": bad, "levels": None if bad else max(st.values())}
    print("form T strata:", res["T_strata"], flush=True)
    for path in sorted(glob.glob(str(Path(__file__).resolve().parent / "inputs" / "*.yaml"))):
        name = Path(path).name
        facts, steps, cands, run = encode_input(T, path)
        if not steps:
            continue
        n = len(steps)
        bf, inds = to_binary(facts, steps, T)
        rU = LB.form_U(n)
        stU, badU = tc.strata(rU)
        res["sizes"][f"U_{n}"] = cnt(rU)
        init = [("st_0", (("F", sk[1], sk[2], sk[3]),)) if sk[0] == "sk" else ("st_0", (("F1", sk[1], sk[2]),))
                for (k, s, sk) in [f for f in facts if f[0] == "st"]]
        Fc = tc.Facts(bf + init)
        t0 = time.time()
        viol = tc.evaluate(rU, Fc, LB.VARS)
        last = Fc.by.get(f"st_{n}", set())
        got = {(F[1], F[2], F[3]) if F[0] == "F" else (F[1], F[2]) for (F,) in last}
        pf = {r for t in range(n) for (r,) in Fc.by.get(f"pf_{t}", ())}
        held, pfb = run_bc(T, path)
        res["inputs"][name] = {"steps": n, "U_cyclic": badU, "U_levels": None if badU else max(stU.values()), "violations": len(viol),
                               "st_last_U": len(got), "st_last_BC": len(held), "st_equal": got == held, "only_U": sorted(map(str, got - held))[:5], "only_BC": sorted(map(str, held - got))[:5],
                               "pre_fail_U": sorted(map(str, pf)), "pre_fail_BC": sorted(map(str, pfb)), "pf_equal": pf == pfb,
                               "binary_facts": len(bf), "closed_facts": sum(len(v) for v in Fc.by.values()), "seconds": round(time.time() - t0, 2)}
        print(name, {k: v for k, v in res["inputs"][name].items() if k not in ("only_U", "only_BC")}, flush=True)
    return res


def enum_cands():
    """#259 の 2（README 追加 12）: halt の候補の束縛を、事実として与えた形と、法則（laws_bc.G10）が列挙した形で比べる。"""
    import glob
    import laws_bc
    import mini
    with contextlib.redirect_stdout(io.StringIO()):
        O = tc.load(tc.root_name())
        for _, name in tc.register_domains(O):
            tc.merge_domain(name, O)
        T = tc.Ontology(O)
    out = {}
    for path in sorted(glob.glob(str(Path(__file__).resolve().parent / "inputs" / "*.yaml"))):
        name = Path(path).name
        row = {}
        for mode in ("given", "enum"):
            facts, steps, cands, run = encode_input(T, path, enum_cands=(mode == "enum"))
            w = mini.World(facts)
            t0 = time.time()
            if mode == "enum":
                for g in (laws_bc.G9A, laws_bc.G10A, laws_bc.G10B):
                    mini.close(g, w)
            for r in steps:
                for g in (laws_bc.G1, laws_bc.G2, laws_bc.G8P, laws_bc.G8A, laws_bc.G8B, laws_bc.G9A, laws_bc.G9B, laws_bc.G9C, laws_bc.G9D, laws_bc.G3, laws_bc.G4, laws_bc.G5):
                    mini.close(g, w)
            for g in (laws_bc.G1, laws_bc.G2, laws_bc.G3, laws_bc.G6, laws_bc.G7):
                mini.close(g, w)
            cset = set()
            for (_, r, _s) in w.rel.get("cand", ()):
                cset.add((r[1],) + tuple(r[2]) if mode == "given" else (r[1],) + tuple(r[2:]))
            errs = [("step", r) for r in steps if w.has(("pre_fail", r))]
            errs += [("halt", s) for (_, s) in w.rel.get("halt_err", ())]
            errs += [("no_confusion", (rr, P)) for (_, rr, P) in w.rel.get("conf", ())]
            errs += [("no_confusion_R", (rr, P, R, kk)) for (_, rr, P, R, kk) in w.rel.get("confR", ())]
            errs += [("unique_names/part_antisymmetric", (x, y)) for (_, _, x, y) in w.rel.get("viol", ())]
            row[mode] = {"cands": cset, "errors": sorted(f"{k}:{v}" for k, v in errs), "facts_closed": w.n, "seconds": round(time.time() - t0, 2)}
        # 対照: 列挙の法則から「組の中の個体が互いに違う」（not eq）、「種類が位置の種類の下位」（isa）の前提を外すと、候補の数がどう変わるか
        ctl = {}
        for cname, keep in (("no_distinct", lambda p: p[0] != "not"), ("no_isa", lambda p: p[0] != "isa")):
            facts, steps, cands, run_ = encode_input(T, path, enum_cands=True)
            w = mini.World(facts)
            mini.close(laws_bc.G9A, w)
            mini.close(laws_bc.G10A, w)
            mini.close([(n, [p for p in prem if keep(p)], h) for n, prem, h in laws_bc.G10B], w)
            ctl[cname] = len(w.rel.get("cand", ()))
        g, e = row["given"], row["enum"]
        out[name] = {"cands_given": len(g["cands"]), "cands_enum": len(e["cands"]), "only_given": [list(x) for x in sorted(g["cands"] - e["cands"])[:5]],
                     "only_enum": [list(x) for x in sorted(e["cands"] - g["cands"])[:5]], "n_only_given": len(g["cands"] - e["cands"]), "n_only_enum": len(e["cands"] - g["cands"]),
                     "controls_cands": ctl, "errors_given": g["errors"], "errors_enum": e["errors"], "errors_equal": g["errors"] == e["errors"], "seconds": [g["seconds"], e["seconds"]]}
        print(name, {k: v for k, v in out[name].items() if k not in ("errors_given", "errors_enum")}, flush=True)
    return out


def alias_worlds():
    """ADR 0009・0010 の世界。base（元）、d0（名詞の別名）、d1（動詞の別名と、それを使う名詞の別名）。test_sig_class.py の with_aliases と同じ。"""
    with contextlib.redirect_stdout(io.StringIO()):
        T, O, _ = tc.build()
    N0 = {k: v for k, v in T.N.items()}
    SUF = "_alias"

    def with_aliases(stage):
        N = copy.deepcopy(N0)
        verbs = {k for k in N if k.split(".")[-1].startswith("v_")}
        xs = [k for k, v in N0.items() if isinstance(v.get("mod"), list) and any(isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in verbs for m in v["mod"])]
        if stage == "base":
            return N
        used = sorted({m["of"][0] for x in xs for m in N0[x]["mod"] if isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in verbs})
        if stage == "d1":
            for v in used:
                N[v + SUF] = copy.deepcopy(N0[v]); N[v + SUF]["display"] = str(N0[v].get("display")) + "（別名）"
        for x in xs:
            a = copy.deepcopy(N0[x]); a["display"] = str(N0[x].get("display")) + "（別名）"
            if stage == "d1":
                for m in a["mod"]:
                    if isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in used:
                        m["of"] = [m["of"][0] + SUF, *m["of"][1:]]
            N[x + SUF] = a
        return N
    return T, O, with_aliases


def equiv_worlds(stages=("base", "d0", "d1")):
    """#257 の 1: 別名を足した世界で、V0（元の評価）と V3（same の文を引く読み + 各関係の反射の規則 + self_same_exists の除去）を比べる。"""
    T, O, with_aliases = alias_worlds()
    V = tc.variables(O)
    rules = tc.law_rules(O)
    out = {"laws": len(rules), "laws_with_same_in_assume": sorted(l for l, r in rules if any(tc.atom(f)[1] == "same" for f in r["assume"])),
           "laws_with_same_in_derive": sorted(l for l, r in rules if any(tc.atom(f)[1] == "same" for f in r["derive"])), "stages": {}}
    for stage in stages:
        N = with_aliases(stage)
        row = {}
        t0 = time.time()
        F0 = tc.Facts(tc.structure_facts(N))
        base_facts = sum(len(v) for v in F0.by.values())
        viol0 = tc.evaluate(rules, F0, V)
        row["V0"] = {"facts_before": base_facts, "facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0), "same_facts": len(F0.by.get("same", ())), "seconds": round(time.time() - t0, 1)}
        t0 = time.time()
        rs = [(l, r) for l, r in rename_same(rules) if l != "self_same_exists"]
        F3 = tc.Facts(tc.structure_facts(N))
        rels = {r for r in F3.by if F3.by[r]}
        rs = rs + reflexive_rules(F3, rels)
        viol3 = tc.evaluate(rs, F3, V)
        keep0 = {r: xs for r, xs in F0.by.items() if r != "same"}
        keep3 = {r: xs for r, xs in F3.by.items() if r != "same_r"}
        diff = {r: (len(keep0.get(r, set()) - keep3.get(r, set())), len(keep3.get(r, set()) - keep0.get(r, set())))
                for r in set(keep0) | set(keep3) if keep0.get(r, set()) != keep3.get(r, set())}
        v0 = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol0}
        v3 = {(l, tuple(sorted(b.items())), str(f).replace("same_r", "same")) for l, b, f in viol3}   # 1 回目は same_r の表記のままで比べ、集合が違って見えた（equiv_worlds_run1.json）
        per_law = lambda vs: dict(sorted(__import__("collections").Counter(l for l, _, _ in vs).items()))
        row["violations_per_law_V0"], row["violations_per_law_V3"] = per_law(viol0), per_law(viol3)
        row["V3"] = {"laws": len(rs), "facts": sum(len(v) for v in F3.by.values()), "violations": len(viol3), "same_facts": len(F3.by.get("same_r", ())),
                     "relations_differ": len(diff), "diff_sample": dict(sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:8]),
                     "violations_only_V3": len(v3 - v0), "violations_only_V0": len(v0 - v3), "seconds": round(time.time() - t0, 1)}
        out["stages"][stage] = row
        print(stage, json.dumps(row, ensure_ascii=False), flush=True)
    return out


def equiv_merge(stages=("d0", "d1")):
    """#257 の 2: 併合の読み（sc_cc_4(x,y) → same(x,y)）を足した世界で、前提に same を持つ 7 本の当たり方を V0 と V3 で数える。"""
    T, O, with_aliases = alias_worlds()
    V = tc.variables(O)
    rules = tc.law_rules(O)
    seven = sorted(l for l, r in rules if any(tc.atom(f)[1] == "same" for f in r["assume"]))
    merge = lambda head: ("merge", {"assume": [{"is": "sc_cc_4", "from": "var1", "to": "var2"}], "derive": [{"is": head, "from": "var1", "to": "var2"}], "require": []})
    out = {"seven": seven, "stages": {}}
    for stage in stages:
        N = with_aliases(stage)
        row = {}
        t0 = time.time()
        r0 = list(rules) + [merge("same")]
        F0 = tc.Facts(tc.structure_facts(N))
        viol0 = tc.evaluate(r0, F0, V)
        row["V0"] = {"facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0), "same_facts": len(F0.by.get("same", ())),
                     "same_facts_distinct_pairs": sum(1 for xs in F0.by.get("same", ()) if xs[0] != xs[1]), "seconds": round(time.time() - t0, 1)}
        t0 = time.time()
        r3 = [(l, r) for l, r in rename_same(rules) if l != "self_same_exists"] + [merge("same_r")]
        F3 = tc.Facts(tc.structure_facts(N))
        rels = {r for r in F3.by if F3.by[r]}
        r3 = r3 + reflexive_rules(F3, rels)
        viol3 = tc.evaluate(r3, F3, V)
        row["V3"] = {"facts": sum(len(v) for v in F3.by.values()), "violations": len(viol3), "same_facts": len(F3.by.get("same_r", ())),
                     "same_facts_distinct_pairs": sum(1 for xs in F3.by.get("same_r", ()) if xs[0] != xs[1]), "seconds": round(time.time() - t0, 1)}
        keep0 = {r: xs for r, xs in F0.by.items() if r != "same"}
        keep3 = {r: xs for r, xs in F3.by.items() if r != "same_r"}
        diff = {r: (len(keep0.get(r, set()) - keep3.get(r, set())), len(keep3.get(r, set()) - keep0.get(r, set())))
                for r in set(keep0) | set(keep3) if keep0.get(r, set()) != keep3.get(r, set())}
        row["relations_differ"] = {r: list(d) for r, d in sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:10]}
        v0 = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol0}
        v3 = {(l, tuple(sorted(b.items())), str(f).replace("same_r", "same")) for l, b, f in viol3}
        row["violations_only_V0"], row["violations_only_V3"] = len(v0 - v3), len(v3 - v0)
        per_law = lambda vs: dict(sorted(__import__("collections").Counter(l for l, _, _ in vs).items()))
        row["violations_per_law_V0"], row["violations_per_law_V3"] = per_law(viol0), per_law(viol3)
        rl0, rl3 = dict(rules), dict(rename_same(rules))
        row["premise_matches"] = {}
        for lid in seven:
            if lid == "self_same_exists":   # V3 では除く（前提 same(x,x) は反射の規則が与える）
                n0 = sum(1 for _ in tc.matches(rl0[lid]["assume"], F0, V))
                row["premise_matches"][lid] = {"V0": n0, "V3": None}
                continue
            m0 = [tuple(sorted(b.items())) for b in tc.matches(rl0[lid]["assume"], F0, V)]
            m3 = [tuple(sorted(b.items())) for b in tc.matches(rl3[lid]["assume"], F3, V)]
            row["premise_matches"][lid] = {"V0": len(m0), "V3": len(m3), "only_V0": len(set(m0) - set(m3)), "only_V3": len(set(m3) - set(m0)),
                                           "sample_only_V3": [dict(x) for x in sorted(set(m3) - set(m0))[:5]], "sample_only_V0": [dict(x) for x in sorted(set(m0) - set(m3))[:5]]}
        out["stages"][stage] = row
        print(stage, json.dumps(row, ensure_ascii=False)[:3000], flush=True)
    return out


def equiv_merge2(stages=("d0", "d1")):
    """#257 の 2（手順 1'）: 構造の類の計算（scl_np_all・scl_np_ref）は元の same のまま。他の 6 本の same を same_m に替え、sc_cc_4 → same_m と反射の規則を足す（V4）。V0（足さない）と比べる。"""
    T, O, with_aliases = alias_worlds()
    V = tc.variables(O)
    rules = tc.law_rules(O)
    six = ["named_mod_share", "one_mod", "root_kind", "sibling", "specific_candidate", "truth_only"]
    import copy
    def to_m(rs):
        out = []
        for lid, l in rs:
            if lid == "self_same_exists":
                continue
            l2 = copy.deepcopy(l)
            if lid in six:
                for part in ("assume", "derive", "require"):
                    for f in l2[part]:
                        if isinstance(f, dict) and f.get("is") == "same":
                            f["is"] = "same_m"
            out.append((lid, l2))
        return out
    merge = ("merge_m", {"assume": [{"is": "sc_cc_4", "from": "var1", "to": "var2"}], "derive": [{"is": "same_m", "from": "var1", "to": "var2"}], "require": []})
    out = {"six": six, "stages": {}}
    for stage in stages:
        N = with_aliases(stage)
        row = {}
        t0 = time.time()
        F0 = tc.Facts(tc.structure_facts(N))
        viol0 = tc.evaluate(rules, F0, V)
        row["V0"] = {"facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0), "seconds": round(time.time() - t0, 1)}
        t0 = time.time()
        F4 = tc.Facts(tc.structure_facts(N))
        rels = {r for r in F4.by if F4.by[r]}
        r4 = to_m(rules) + [merge] + reflexive_rules(F4, rels)
        r4 = [(l, r) if not l.startswith("refl_") else (l, __import__("json").loads(__import__("json").dumps(r).replace("same_r", "same_m"))) for l, r in r4]
        viol4 = tc.evaluate(r4, F4, V)
        row["V4"] = {"laws": len(r4), "facts": sum(len(v) for v in F4.by.values()), "violations": len(viol4), "same_m_facts": len(F4.by.get("same_m", ())),
                     "same_m_distinct_pairs": sum(1 for xs in F4.by.get("same_m", ()) if xs[0] != xs[1]), "sc_cc_4_pairs": len(F4.by.get("sc_cc_4", ())), "seconds": round(time.time() - t0, 1)}
        keep0 = {r: xs for r, xs in F0.by.items() if r != "same"}
        keep4 = {r: xs for r, xs in F4.by.items() if r != "same_m"}
        diff = {r: (len(keep0.get(r, set()) - keep4.get(r, set())), len(keep4.get(r, set()) - keep0.get(r, set())))
                for r in set(keep0) | set(keep4) if keep0.get(r, set()) != keep4.get(r, set())}
        row["relations_differ"] = {r: list(d) for r, d in sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:12]}
        v0 = {(l, tuple(sorted(b.items())), str(f)) for l, b, f in viol0}
        v4 = {(l, tuple(sorted(b.items())), str(f).replace("same_m", "same")) for l, b, f in viol4}
        row["violations_only_V0"], row["violations_only_V4"] = len(v0 - v4), len(v4 - v0)
        per_law = lambda vs: dict(sorted(__import__("collections").Counter(l for l, _, _ in vs).items()))
        row["violations_per_law_V0"], row["violations_per_law_V4"] = per_law(viol0), per_law(viol4)
        rl0, rl4 = dict(rules), dict(r4)
        row["premise_matches"] = {}
        for lid in six:
            m0 = [tuple(sorted(b.items())) for b in tc.matches(rl0[lid]["assume"], F0, V)]
            m4 = [tuple(sorted(b.items())) for b in tc.matches(rl4[lid]["assume"], F4, V)]
            row["premise_matches"][lid] = {"V0": len(m0), "V4": len(m4), "only_V0": len(set(m0) - set(m4)), "only_V4": len(set(m4) - set(m0)),
                                           "sample_only_V0": [dict(x) for x in sorted(set(m0) - set(m4))[:5]], "sample_only_V4": [dict(x) for x in sorted(set(m4) - set(m0))[:5]]}
        out["stages"][stage] = row
        print(stage, json.dumps(row, ensure_ascii=False)[:4000], flush=True)
    return out


SIX = ["named_mod_share", "one_mod", "root_kind", "sibling", "specific_candidate", "truth_only"]


def to_same_m(rs, only=SIX):
    """only の法則の same を same_m に替える。self_same_exists は除く（反射の規則が与える）。"""
    import copy
    out = []
    for lid, l in rs:
        if lid == "self_same_exists":
            continue
        l2 = copy.deepcopy(l)
        if lid in only:
            for part in ("assume", "derive", "require"):
                for f in l2[part]:
                    if isinstance(f, dict) and f.get("is") == "same":
                        f["is"] = "same_m"
        out.append((lid, l2))
    return out


MERGE_M = ("merge_m", {"assume": [{"is": "sc_cc_4", "from": "var1", "to": "var2"}], "derive": [{"is": "same_m", "from": "var1", "to": "var2"}], "require": []})


def refl_m(F):
    rels = {r for r in F.by if F.by[r] and r != "sc_cc_4"}
    return [(l, json.loads(json.dumps(r).replace("same_r", "same_m"))) for l, r in reflexive_rules(F, rels)]


def probe_merge():
    """#257 の 3（README 追加 6）。6 本それぞれの前提を、定数に束縛した文として与えた小さな世界で、V0 と V4 を比べる。さらに世界 M の上で、sibling の当たる組を一部、併合する。"""
    with contextlib.redirect_stdout(io.StringIO()):
        T, O, _ = tc.build()
    V = tc.variables(O)
    rules = tc.law_rules(O)
    rd = dict(rules)
    out = {"probe": {}, "M": {}}
    for lid in SIX:
        l = rd[lid]
        names = {}
        sub = lambda a: names.setdefault(a, f"c{len(names) + 1}") if a in V else a
        facts, pairs = [], []
        for f in l["assume"]:
            neg, rel, args = tc.atom(f)
            xs = tuple(sub(a) for a in args)
            if rel == "same":
                if neg:
                    pairs.append(xs)
            elif not neg:
                facts.append((rel, xs))
        row = {"pairs": pairs, "premise_atoms": [str(tc.atom(f)[:2]) for f in l["assume"]]}
        for cond, extra in (("a_control", []), ("b_one_way", [("sc_cc_4", p) for p in pairs]), ("c_both_ways", [("sc_cc_4", p) for p in pairs] + [("sc_cc_4", p[::-1]) for p in pairs])):
            F0 = tc.Facts(facts + extra)
            m0 = sum(1 for _ in tc.matches(l["assume"], F0, V))
            v0 = tc.evaluate([(lid, l)], F0, V)
            F4 = tc.Facts(facts + extra)
            r4 = [(x, y) for x, y in to_same_m([(lid, l)])] + [MERGE_M] + refl_m(F4)
            lm = dict(r4)[lid]
            F4 = tc.Facts(facts + extra)
            F4b = tc.Facts(facts + extra)
            tc.evaluate(r4, F4b, V)   # same_m を導いて閉じる
            m4 = sum(1 for _ in tc.matches(lm["assume"], F4b, V))
            v4 = tc.evaluate(r4, tc.Facts(facts + extra), V)
            row[cond] = {"V0_matches": m0, "V0_violations": len(v0), "V4_matches": m4, "V4_violations": len(v4), "same_m_pairs_distinct": sum(1 for xs in F4b.by.get("same_m", ()) if xs[0] != xs[1])}
        out["probe"][lid] = row
        print(lid, json.dumps(row, ensure_ascii=False)[:1200], flush=True)
    # 世界 M（syntax_facts()）。sibling の当たりのうち、名前の違う組を k 組、併合する（sc_cc_4 を与える。両向き）。
    T, rules, F0, base, viol0 = closed_world()
    V = tc.variables(T.O)
    rd = dict(rules)
    ms = sorted({tuple(b[v] for v in ("var1", "var2")) for b in tc.matches(rd["sibling"]["assume"], F0, V)})
    out["M"]["sibling_pairs"] = len(ms)
    out["M"]["V0"] = {"facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0), "r_pair": len(F0.by.get("r_pair", ())), "violations_per_law": dict(__import__("collections").Counter(l for l, _, _ in viol0))}
    for k in (0, 10, 100):
        pick = ms[:k]
        extra = [("sc_cc_4", p) for p in pick] + [("sc_cc_4", p[::-1]) for p in pick]
        F4 = tc.Facts(T.syntax_facts() + extra)
        F0k = tc.Facts(T.syntax_facts() + extra)
        v0 = tc.evaluate(rules, F0k, V)
        r4 = to_same_m(rules) + [MERGE_M] + refl_m(F4)
        v4 = tc.evaluate(r4, F4, V)
        keep0 = {r: set(xs) for r, xs in F0k.by.items() if r not in ("same",)}
        keep4 = {r: set(xs) for r, xs in F4.by.items() if r not in ("same_m",)}
        diff = {r: (len(keep0.get(r, set()) - keep4.get(r, set())), len(keep4.get(r, set()) - keep0.get(r, set()))) for r in set(keep0) | set(keep4) if keep0.get(r, set()) != keep4.get(r, set())}
        row = {"merged_pairs_each_way": k, "V0": {"facts": sum(len(v) for v in F0k.by.values()), "violations": len(v0), "r_pair": len(F0k.by.get("r_pair", ()))},
               "V4": {"facts": sum(len(v) for v in F4.by.values()), "violations": len(v4), "r_pair": len(F4.by.get("r_pair", ())), "same_m_distinct": sum(1 for xs in F4.by.get("same_m", ()) if xs[0] != xs[1])},
               "relations_differ": {r: list(d) for r, d in sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:10]},
               "violations_per_law_V0": dict(__import__("collections").Counter(l for l, _, _ in v0)), "violations_per_law_V4": dict(__import__("collections").Counter(l for l, _, _ in v4)),
               "sibling_matches_V0": sum(1 for _ in tc.matches(rd["sibling"]["assume"], F0k, V)), "sibling_matches_V4": sum(1 for _ in tc.matches(dict(r4)["sibling"]["assume"], F4, V))}
        out["M"][f"k{k}"] = row
        print("M", k, json.dumps(row, ensure_ascii=False)[:1500], flush=True)
    return out


def equiv_merge3(stage="d0", mode="six", variant="copy"):
    """README 追加 7: 別名の節点に、元の節点と同じ基礎の文を与えた世界で、V0 と V4 を比べる。"""
    T, O, with_aliases = alias_worlds()
    V = tc.variables(O)
    rules = tc.law_rules(O)
    N = with_aliases(stage)
    aliases = {k[:-len("_alias")]: k for k in N if k.endswith("_alias") and k not in T.N}
    base_syn = list(T.syntax_facts())
    base_sc = set(tc.structure_facts(T.N))
    extra_sc = [f for f in tc.structure_facts(N) if f not in base_sc]
    copies = []
    for rel, xs in base_syn:
        if any(a in aliases for a in xs):
            copies.append((rel, tuple(aliases.get(a, a) for a in xs)))
    al_names = set(aliases.values())
    out_variant = {}
    if variant == "parent":
        par = {}
        for rel, xs in copies:
            if rel in ("is", "extends") and len(xs) == 2 and xs[0] in al_names and xs[1] not in al_names:
                par.setdefault(xs[0], xs[1])
        order = sorted(par)
        new_par = {a: par[order[(i + 1) % len(order)]] for i, a in enumerate(order)}
        copies = [(rel, (xs[0], new_par[xs[0]]) if rel in ("is", "extends") and len(xs) == 2 and xs[0] in new_par and xs[1] == par[xs[0]] else xs) for rel, xs in copies]
        out_variant = {"aliases_with_parent": len(order), "aliases_parent_changed": sum(1 for a in order if new_par[a] != par[a])}
    elif variant == "nomod":
        n0 = len(copies)
        copies = [(rel, xs) for rel, xs in copies if not (rel in ("mod", "mod_by_name") and xs[0] in al_names)]
        out_variant = {"dropped_facts": n0 - len(copies)}
    facts = base_syn + extra_sc + copies
    out = {"variant": variant, **out_variant, "aliases": len(aliases), "base_syntax_facts": len(base_syn), "extra_sc_facts": len(extra_sc), "copied_syntax_facts": len(copies)}
    t0 = time.time()
    F0 = tc.Facts(facts)
    viol0 = tc.evaluate(rules, F0, V)
    out["V0"] = {"facts": sum(len(v) for v in F0.by.values()), "violations": len(viol0), "violations_per_law": dict(__import__("collections").Counter(l for l, _, _ in viol0)),
                 "r_pair": len(F0.by.get("r_pair", ())), "sc_cc_4_pairs": len(F0.by.get("sc_cc_4", ())), "seconds": round(time.time() - t0, 1)}
    t0 = time.time()
    F4 = tc.Facts(facts)
    only = SIX if mode == "six" else sorted(l for l, r in rules if any(isinstance(f, dict) and f.get("is") == "same" for part in ("assume", "derive", "require") for f in r[part]) and l not in ("scl_np_all", "scl_np_ref", "self_same_exists"))
    out["mode"], out["renamed_laws"] = mode, only
    r4 = to_same_m(rules, only) + [MERGE_M] + refl_m(F4)
    viol4 = tc.evaluate(r4, F4, V)
    out["V4"] = {"laws": len(r4), "facts": sum(len(v) for v in F4.by.values()), "violations": len(viol4), "violations_per_law": dict(__import__("collections").Counter(l for l, _, _ in viol4)),
                 "r_pair": len(F4.by.get("r_pair", ())), "same_m_distinct": sum(1 for xs in F4.by.get("same_m", ()) if xs[0] != xs[1]), "seconds": round(time.time() - t0, 1)}
    keep0 = {r: set(xs) for r, xs in F0.by.items() if r != "same"}
    keep4 = {r: set(xs) for r, xs in F4.by.items() if r not in ("same", "same_m")}
    diff = {r: (len(keep0.get(r, set()) - keep4.get(r, set())), len(keep4.get(r, set()) - keep0.get(r, set()))) for r in set(keep0) | set(keep4) if keep0.get(r, set()) != keep4.get(r, set())}
    out["relations_differ"] = {r: list(d) for r, d in sorted(diff.items(), key=lambda kv: -sum(kv[1]))[:15]}
    rl0, rl4 = dict(rules), dict(r4)
    out["premise_matches"] = {}
    for lid in SIX:
        m0 = {tuple(sorted(b.items())) for b in tc.matches(rl0[lid]["assume"], F0, V)}
        m4 = {tuple(sorted(b.items())) for b in tc.matches(rl4[lid]["assume"], F4, V)}
        out["premise_matches"][lid] = {"V0": len(m0), "V4": len(m4), "only_V0": len(m0 - m4), "only_V4": len(m4 - m0), "sample_only_V0": [dict(x) for x in sorted(m0 - m4)[:5]], "sample_only_V4": [dict(x) for x in sorted(m4 - m0)[:5]]}
    print(json.dumps(out, ensure_ascii=False)[:5000], flush=True)
    return out


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "same_census":
        same_census()
    elif cmd == "equiv_worlds":
        stages = tuple(sys.argv[2].split(",")) if len(sys.argv) > 2 else ("base", "d0", "d1")
        res = equiv_worlds(stages)
        Path(__file__).resolve().parent.joinpath("results", "equiv_worlds.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "equiv_merge":
        stages = tuple(sys.argv[2].split(",")) if len(sys.argv) > 2 else ("d0", "d1")
        res = equiv_merge(stages)
        Path(__file__).resolve().parent.joinpath("results", "equiv_merge.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "equiv_merge2":
        stages = tuple(sys.argv[2].split(",")) if len(sys.argv) > 2 else ("d0", "d1")
        res = equiv_merge2(stages)
        Path(__file__).resolve().parent.joinpath("results", "equiv_merge2.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "probe_merge":
        res = probe_merge()
        Path(__file__).resolve().parent.joinpath("results", "probe_merge.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "equiv_merge3":
        mode = sys.argv[3] if len(sys.argv) > 3 else "six"
        stage_name = sys.argv[2] if len(sys.argv) > 2 else "d0"
        variant = sys.argv[4] if len(sys.argv) > 4 else "copy"
        res = equiv_merge3(stage_name, "six" if mode != "all" else "all", variant)
        fname = f"equiv_merge3_{stage_name}" if variant == "copy" else f"equiv_merge4_{variant}"
        Path(__file__).resolve().parent.joinpath("results", fname + ("_all" if mode == "all" else "") + ".json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "inputs_laws_a":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        res = inputs_laws_a()
        Path(__file__).resolve().parent.joinpath("results", "inputs_laws_a.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "stage2":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        res = stage2()
        Path(__file__).resolve().parent.joinpath("results", "stage2.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "enum_cands":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        res = enum_cands()
        Path(__file__).resolve().parent.joinpath("results", "enum_cands.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "inputs_laws":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        res = inputs_laws()
        Path(__file__).resolve().parent.joinpath("results", "inputs_laws_bc.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    elif cmd == "equiv_same":
        equiv_same()
    else:
        print(__doc__)
        sys.exit(2)
