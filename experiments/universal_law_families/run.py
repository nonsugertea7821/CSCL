#!/usr/bin/env python3
"""法則の型 F1・F2 を全称法則にする実験（README.md の手順 1〜4）。
使い方: python3 -I run.py families | checker | equiv | count | all   結果は results/summary.json。判定はしない。"""
import collections, json, os, shutil, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
RES = HERE / "results"; TMP = RES / "tmp"
RES.mkdir(exist_ok=True)


def load():
    import type_checker as T
    TT, O, Dm = T.build()
    return T, TT, O


def families(T, O):
    V = T.variables(O)

    def canon(l):
        vm = {}
        def a(x):
            return vm.setdefault(x, "v%d" % len(vm)) if x in V else "C"
        def at(f):
            return ("R", a(f["from"]) if "from" in f else None, a(f["to"]) if "to" in f else None, bool(f.get("neg")))
        return (tuple(at(f) for f in l["assume"]), tuple(at(f) for f in l["derive"]), len(l["require"]), len(l.get("govern") or []))
    fam = collections.defaultdict(list)
    for lid, l in T.law_rules(O):
        fam[canon(l)].append(lid)
    f1 = next(v for k, v in fam.items() if len(k[0]) == 1 and len(k[1]) == 1 and k[2] == 0 and "C" not in str(k) and k[0][0][1:3] == ("v0", "v1") and k[1][0][1:3] == ("v0", "v1"))
    f2 = next(v for k, v in fam.items() if len(k[0]) == 2 and len(k[1]) == 1 and k[2] == 0 and not any(x[3] for x in k[0]) and k[0][0][1:3] == ("v0", "v1") and k[0][1][1:3] == ("v1", "v2") and k[1][0][1:3] == ("v0", "v2"))
    # 関係名だけを抽象した型（census の再現）
    def rel_abs(l):
        vm = {}
        def a(x):
            return vm.setdefault(x, "v%d" % len(vm)) if x in V else x
        def at(f):
            return ("R", a(f.get("from")) if "from" in f else None, a(f.get("to")) if "to" in f else None, bool(f.get("neg")), json.dumps(f.get("at"), sort_keys=True, default=str) if f.get("at") else None)
        return (tuple(at(f) for f in l["assume"]), tuple(at(f) for f in l["require"]), tuple(at(f) for f in l["derive"]), tuple(sorted(map(str, l.get("govern") or []))))
    ra = collections.defaultdict(list)
    for lid, l in T.law_rules(O):
        ra[rel_abs(l)].append(lid)
    return dict(law_rule=len(T.law_rules(O)), types_rel_abstracted=len(ra), types_ge2=sum(1 for v in ra.values() if len(v) >= 2),
                laws_in_types_ge2=sum(len(v) for v in ra.values() if len(v) >= 2),
                types_all_abstracted=len(fam), F1=sorted(f1), F2=sorted(f2)), f1, f2


def cmd_families():
    T, TT, O = load()
    r, f1, f2 = families(T, O)
    out = dict(r); out["F1_n"], out["F2_n"] = len(f1), len(f2)
    # 全位置が変数かどうか（正規形の定数 C が 0）は、F1・F2 の定義に含まれる（"C" を含む型は選ばない）。
    (RES / "families.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    print({k: v for k, v in out.items() if k not in ("F1", "F2")})
    return out


# ---------------------------------------------------------------- 段階 1
CFG = """root: cscl/library/signature/signature.yaml
library:
  - ulaw.yaml
  - cscl/library/ontology/*.yaml
  - cscl/library/syntax/*.yaml
  - cscl/library/runtime/*.yaml
  - cscl/library/std/*.yaml
  - cscl/library/ja_basic/*.yaml
  - cscl/library/en_basic/*.yaml
include: []
exclude: []
runs: []
checkers: {}
"""


def asm(law, x):
    return f"  - {{is: v_assume, from: {law}, to: {x}}}"


def drv(law, x):
    return f"  - {{is: v_derive, from: {law}, to: {x}}}"


FORMS = {
    "OK（対照: 関係が定数の普通の法則）": (
        ["  u_ok: {is: law_rule, display: 対照}"],
        [asm("u_ok", "{is: part, from: var1, to: var2}"), drv("u_ok", "{is: exists, from: var1}")]),
    "A（前提の関係の位置に変数）": (
        ["  u_a: {is: law_rule, display: A}"],
        [asm("u_a", "{is: var_r, from: var1, to: var2}"), drv("u_a", "{is: exists, from: var1}")]),
    "B（導く文の関係の位置に変数。包含 include(R, S)）": (
        ["  u_b: {is: law_rule, display: B}"],
        [asm("u_b", "{is: u_include, from: var_r, to: var_s}"), asm("u_b", "{is: part, from: var1, to: var2}"), drv("u_b", "{is: var_s, from: var1, to: var2}")]),
    "C（3つの関係の書き方。導く側に新しい個体 var4）": (
        ["  u_c: {is: law_rule, display: C}"],
        [asm("u_c", "{is: fact_verb, from: var1, to: var_r}"), asm("u_c", "{is: fact_from, from: var1, to: var2}"), asm("u_c", "{is: fact_to, from: var1, to: var3}"),
         asm("u_c", "{is: u_include, from: var_r, to: var_s}"),
         drv("u_c", "{is: fact_verb, from: var4, to: var_s}"), drv("u_c", "{is: fact_from, from: var4, to: var2}"), drv("u_c", "{is: fact_to, from: var4, to: var3}")]),
    "D（3つの関係の書き方。導く側の個体は前提の var1。動詞をもう1つ付ける）": (
        ["  u_d: {is: law_rule, display: D}"],
        [asm("u_d", "{is: fact_verb, from: var1, to: var_r}"), asm("u_d", "{is: u_include, from: var_r, to: var_s}"),
         drv("u_d", "{is: fact_verb, from: var1, to: var_s}")]),
    "D2（Dの宣言を、前提が `exists` だけの法則 `u_decl` が導く文 `u_include(v_use, v_depend)` で書く。ulaw の事実 v_use に v_depend の動詞が付くことを、別の法則 u_w が求める）": (
        ["  u_d2: {is: law_rule, display: D2}", "  u_w: {is: law_rule, display: D2 の確認}", "  u_decl: {is: law_rule, display: 宣言}"],
        [asm("u_d2", "{is: fact_verb, from: var1, to: var_r}"), asm("u_d2", "{is: u_include, from: var_r, to: var_s}"), drv("u_d2", "{is: fact_verb, from: var1, to: var_s}"),
         asm("u_w", "{is: fact_verb, from: var1, to: v_use}"), "  - {is: v_require, from: u_w, to: {is: fact_verb, from: var1, to: v_depend}}",
         asm("u_decl", "{is: exists, from: var1}"), drv("u_decl", "{is: u_include, from: v_use, to: v_depend}")]),
    "D2 対照（宣言を導く法則 u_decl を置かない）": (
        ["  u_d2: {is: law_rule, display: D2}", "  u_w: {is: law_rule, display: D2 の確認}"],
        [asm("u_d2", "{is: fact_verb, from: var1, to: var_r}"), asm("u_d2", "{is: u_include, from: var_r, to: var_s}"), drv("u_d2", "{is: fact_verb, from: var1, to: var_s}"),
         asm("u_w", "{is: fact_verb, from: var1, to: v_use}"), "  - {is: v_require, from: u_w, to: {is: fact_verb, from: var1, to: v_depend}}"]),
    "D3（宣言を、領域の事実 `{is: u_incl, from: v_use, to: v_depend}` として書く）": (
        ["  u_d2: {is: law_rule, display: D2}"],
        [asm("u_d2", "{is: fact_verb, from: var1, to: var_r}"), asm("u_d2", "{is: u_include, from: var_r, to: var_s}"), drv("u_d2", "{is: fact_verb, from: var1, to: var_s}"),
         "  - {is: u_incl, from: v_use, to: v_depend}"]),
}


def ulaw_text(inds, facts, nodes=()):
    return "\n".join(["domain: ulaw", "", "nodes:", "  u_incl: {display: 包含する, extends: occurrent, from: any, to: any, holds: [{is: refer, from: from, to: to}]}"] + list(nodes) + ["", "individuals:", "  ulaw: {is: domain, display: 全称法則の試み}",
                      "  u_include: {is: law_relation, display: 包含する}",
                      "  var_r: {is: variable, display: 関係の変数R}", "  var_s: {is: variable, display: 関係の変数S}"] + inds +
                     ["", "facts:", "  - {is: v_use, from: ulaw, to: syntax}"] + facts) + "\n"


def run_copy(name, inds, facts, nodes=()):
    d = TMP / name
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(parents=True)
    shutil.copytree(ROOT / "cscl", d / "cscl", ignore=shutil.ignore_patterns("__pycache__", "trial"))
    shutil.copy(ROOT / "cscl.yaml", d / "cscl.yaml"); shutil.copy(ROOT / "cscl.sig_class.yaml", d / "cscl.sig_class.yaml")
    (d / "cfg.yaml").write_text(CFG, encoding="utf-8")
    (d / "ulaw.yaml").write_text(ulaw_text(inds, facts, nodes), encoding="utf-8")
    env = dict(os.environ, CSCL_CONFIG="cfg.yaml")
    p = subprocess.run([sys.executable, "-I", "cscl/bootstrap/type_checker/type_checker.py"], cwd=d, env=env, capture_output=True, text=True, timeout=600)
    txt = (p.stdout + p.stderr).strip().splitlines()
    return dict(exit=p.returncode, head=txt[:1], errors=[l for l in txt if l.startswith(" - ")][:6], n_errors=sum(1 for l in txt if l.startswith(" - ")),
                tail=(txt[-3:] if p.returncode and not any(l.startswith(" - ") for l in txt) else []))


def cmd_checker():
    out = {}
    for i, (k, (inds, facts)) in enumerate(FORMS.items()):
        out[k] = run_copy(f"s1_{i}", inds, facts)
        print(k, "→ exit", out[k]["exit"], out[k]["head"], out[k]["errors"][:3])
    (RES / "stage1.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    return out


# ---------------------------------------------------------------- 段階 2
def decls(T, O, f1, f2):
    inc, comp = [], []
    for lid in f1:
        l = O["laws"][lid]
        inc.append((T.atom(l["assume"][0])[1], T.atom(l["derive"][0])[1], lid))
    for lid in f2:
        l = O["laws"][lid]
        a, b = l["assume"]
        # 前提 R(x, z)・S(z, y) の順（変数の使い方の正規形で、1つ目が x→z、2つ目が z→y）
        comp.append((T.atom(a)[1], T.atom(b)[1], T.atom(l["derive"][0])[1], lid))
    return inc, comp


def close_schema(T, rest, inc, comp, F, V, st):
    """元の evaluate とは別に書く評価。層ごとに、規則と全称法則（宣言の文から読む）を、増えなくなるまで素朴に当てはめる。"""
    for level in sorted(set(st.values())):
        layer = [(compile := T.compile_atoms(l["assume"]), [T.atom(f)[1:] for f in l["derive"] if st[T.atom(f)[1]] == level])
                 for lid, l in rest if any(st[T.atom(f)[1]] == level for f in l["derive"])]
        while True:
            new = []
            for cs, outs in layer:
                for b in list(T._match(cs, 0, F, V, {})):
                    for rel, args in outs:
                        new.append((rel, tuple(b.get(a, a) if a in V else a for a in args)))
            for R, S in inc:   # include(R, S) ∧ R(x, y) → S(x, y)
                if st.get(S) == level:
                    new += [(S, xs) for xs in list(F.by.get(R, ()))]
            for R, S, Tt in comp:   # compose(R, S, T) ∧ R(x, z) ∧ S(z, y) → T(x, y)
                if st.get(Tt) == level:
                    first = collections.defaultdict(list)
                    for (z, y) in F.by.get(S, ()):
                        first[z].append(y)
                    for (x, z) in list(F.by.get(R, ())):
                        new += [(Tt, (x, y)) for y in first.get(z, ())]
            ch = False
            for rel, xs in new:
                ch |= F.add(rel, xs)
            if not ch:
                break


def violations(T, rules, F, V):
    out = []
    for lid, l in rules:
        for f in l["require"]:
            for b in T.matches(l["assume"], F, V):
                if next(T.matches([f], F, V, b), None) is None:
                    out.append((lid, b, f))
    return out


def cmd_equiv():
    T, TT, O = load()
    V = T.variables(O)
    rules = T.law_rules(O)
    _, f1, f2 = families(T, O)
    base = TT.syntax_facts()
    F0 = T.Facts(base)
    v0 = T.evaluate(rules, F0, V)
    inc, comp = decls(T, O, f1, f2)
    drop = set(f1) | set(f2)
    rest = [(lid, l) for lid, l in rules if lid not in drop]
    st, bad = T.strata(rules)
    assert not bad
    F1 = T.Facts(base)
    close_schema(T, rest, [(a, b) for a, b, _ in inc], [(a, b, c) for a, b, c, _ in comp], F1, V, st)
    v1 = violations(T, rest, F1, V)
    Fc = T.Facts(base)   # 対照: 46 本を落とし、全称法則も置かない
    close_schema(T, rest, [], [], Fc, V, st)
    rels = sorted(set(F0.by) | set(F1.by))
    diff = {r: dict(orig=len(F0.by.get(r, ())), schema=len(F1.by.get(r, ())), only_orig=len(F0.by.get(r, set()) - F1.by.get(r, set())),
                    only_schema=len(F1.by.get(r, set()) - F0.by.get(r, set()))) for r in rels}
    heads = sorted({b for _, b, _ in inc} | {c for _, _, c, _ in comp})
    out = dict(base_facts=len(base), orig_total=sum(len(v) for v in F0.by.values()), schema_total=sum(len(v) for v in F1.by.values()),
               relations=len(rels), relations_differing=[r for r, d in diff.items() if d["only_orig"] or d["only_schema"]],
               head_relations_of_F1_F2=len(heads), derived_in_head_relations_orig=sum(len(F0.by.get(r, ())) for r in heads),
               violations_orig=len(v0), violations_schema=len(v1), include_decls=len(inc), compose_decls=len(comp),
               decls_include=[(a, b) for a, b, _ in inc], decls_compose=[(a, b, c) for a, b, c, _ in comp], per_relation=diff,
               include_distinct_pairs=len({(a, b) for a, b, _ in inc}), compose_distinct_triples=len({(a, b, c) for a, b, c, _ in comp}),
               violations_control=len(violations(T, rest, Fc, V)), control_total_without_F1_F2=sum(len(v) for v in Fc.by.values()), control_relations_differing=sum(1 for r in rels if Fc.by.get(r, set()) != F0.by.get(r, set())),
               include_R_eq_S=sum(1 for a, b, _ in inc if a == b), compose_all_same=sum(1 for a, b, c, _ in comp if a == b == c))
    (RES / "stage2.json").write_text(json.dumps(out, ensure_ascii=False, indent=1, default=str), encoding="utf-8")
    print({k: v for k, v in out.items() if k not in ("per_relation", "decls_include", "decls_compose")})
    return out


# ---------------------------------------------------------------- 段階 3
def cmd_count():
    T, TT, O = load()
    _, f1, f2 = families(T, O)
    n_law = len(T.law_rules(O))
    s1 = sum(len(O["laws"][l]["assume"]) + len(O["laws"][l]["derive"]) for l in f1)
    s2 = sum(len(O["laws"][l]["assume"]) + len(O["laws"][l]["derive"]) for l in f2)
    # 全称法則の文: 包含 = 宣言の文 include(R,S) の前提 1 + R(x,y) の前提 1 + 導く 1。合成 = 宣言の3つの前提 + R(x,z)・S(z,y) の前提 2 + 導く 1。
    uni_inc, uni_comp = 3, 6
    decl_inc, decl_comp = len(f1), len(f2)          # 宣言の文（include 1 つ = 2 項の文 1 つ）
    decl_comp_split = 3 * len(f2)                  # compose は 3 項。2 項の文 3 つ（first・second・result）に分けた数
    out = dict(law_rule_orig=n_law, law_rule_after=n_law - len(f1) - len(f2) + 2, sentences_F1_orig=s1, sentences_F2_orig=s2, sentences_orig=s1 + s2,
               sentences_universal=uni_inc + uni_comp, decl_sentences_include=decl_inc, decl_sentences_compose_split=decl_comp_split,
               sentences_after=uni_inc + uni_comp + decl_inc + decl_comp_split)
    (RES / "stage3.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    print(out)
    return out


if __name__ == "__main__":
    c = sys.argv[1] if len(sys.argv) > 1 else "all"
    for name, fn in (("families", cmd_families), ("checker", cmd_checker), ("equiv", cmd_equiv), ("count", cmd_count)):
        if c in (name, "all"):
            print("==", name); fn()
