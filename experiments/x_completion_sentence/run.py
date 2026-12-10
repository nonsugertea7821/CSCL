"""実験X。使い方: python -I run.py"""
import collections, json, os, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T

Tc, O, Dm, _ = T.check_all()
V = T.variables(Tc.O)
rules = T.law_rules(Tc.O)

def args_of(f):
    return [a for a in T.atom(f)[2]]

# ---- 1. 規則の形の census ----
deriving = [(lid, l) for lid, l in rules if l["derive"]]
census = collections.Counter()
by_rel = collections.defaultdict(list)
for lid, l in deriving:
    head_vars = {a for h in l["derive"] for a in args_of(h) if a in V}
    body_vars = {a for f in l["assume"] for a in args_of(f) if a in V}
    shape = []
    if body_vars - head_vars: shape.append("存在量化（頭に出ない変数）")
    if any(T.atom(f)[0] and T.atom(f)[1] != "same" for f in l["assume"]): shape.append("否定（same 以外）")
    if any(T.atom(f)[1] == "same" and T.atom(f)[0] for f in l["assume"]): shape.append("≠（same の否定）")
    if any(T.counted(f) for f in l["assume"]): shape.append("個数の限定")
    if len(l["derive"]) > 1: shape.append("頭が複数")
    if any(a not in V for h in l["derive"] for a in args_of(h)): shape.append("頭に定数")
    if len({T.atom(h)[1] for h in l["derive"]}) > 1: shape.append("頭の関係が複数")
    for s in shape: census[s] += 1
    if not shape: census["どれも無し（肯定の本体で、頭の変数だけ）"] += 1
    for h in l["derive"]: by_rel[T.atom(h)[1]].append(lid)
n_rel = len(by_rel)
n_multi = sum(1 for r, ls in by_rel.items() if len(ls) > 1)

# ---- 2. 支持の検査 ----
F0 = T.Facts(Tc.syntax_facts())
F = T.Facts(Tc.syntax_facts())
viol_eval = T.evaluate(rules, F, V)
unsupported = collections.Counter(); per_rel = {}
for rel in by_rel:
    sup = set(F0.by.get(rel, ()))
    for lid, l in deriving:
        for h in l["derive"]:
            if T.atom(h)[1] != rel: continue
            for b in T.matches(l["assume"], F, V):
                sup.add(tuple(b.get(a, a) if a in V else a for a in args_of(h)))
    final = set(F.by.get(rel, ()))
    bad = final - sup
    per_rel[rel] = dict(final=len(final), stated=len(F0.by.get(rel, ())), unsupported=len(bad))
    if bad: unsupported[rel] = len(bad)
# 規則が閉じている（⇐）: 各規則の頭は、最終の F に入っている
not_closed = 0
for lid, l in deriving:
    for b in T.matches(l["assume"], F, V):
        for h in l["derive"]:
            if not F.has(T.atom(h)[1], tuple(b.get(a, a) if a in V else a for a in args_of(h))): not_closed += 1

res = dict(rules_total=len(rules), deriving_rules=len(deriving), derived_relations=n_rel, relations_with_multiple_rules=n_multi,
           census=dict(census), eval_violations=len(viol_eval), unsupported_total=sum(unsupported.values()),
           unsupported_by_relation=dict(unsupported), rule_heads_missing_from_closure=not_closed,
           relations_with_stated_and_derived=sum(1 for r, d in per_rel.items() if d["stated"]))
print(json.dumps(res, ensure_ascii=False, indent=1))

# ---- 3. 書く形（r_ancestor）----
SYN = "cscl/library/syntax/syntax.yaml"
sup_lines = """  r_ancestor_sup1: {is: law_relation, display: 祖先であることの支持（上位である）}
  r_ancestor_sup2: {is: law_relation, display: 祖先であることの支持（上位の祖先がある）}
"""
law_lines = """  ancestor_sup1:
    display: 祖先であることの支持（上位である）
    kind: law_rule
  ancestor_sup2:
    display: 祖先であることの支持（上位の祖先がある）
    kind: law_rule
"""
def copy_to(d):
    for item in ("cscl", "cscl.yaml", "cscl.sig_class.yaml"):
        s = os.path.join(ROOT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
def run_tc(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "cscl/bootstrap/type_checker/type_checker.py")], cwd=d, capture_output=True, text=True)
    return dict(code=r.returncode, out=r.stdout.strip().splitlines()[:8], err=r.stderr[-300:])
write_res = {}
def add_after(d, anchor, text):
    p = os.path.join(d, SYN); s = open(p, encoding="utf-8").read()
    assert anchor in s, anchor
    open(p, "w", encoding="utf-8").write(s.replace(anchor, anchor + text, 1))
with open(os.path.join(ROOT, SYN), encoding="utf-8") as fh:
    syn = fh.read()
anc_rel = "  r_ancestor: {is: law_relation, display: 祖先である}\n"
ancestor_law_anchor = "  - {is: v_derive, from: ancestor_by_step, to: {is: r_ancestor, from: var1, to: var2}}\n"
IND_REL = """  r_ancestor_sup1: {is: law_relation, display: 祖先であることの支持（上位である）}
  r_ancestor_sup2: {is: law_relation, display: 祖先であることの支持（上位の祖先がある）}
"""
IND_LAW = """  ancestor_sup1: {is: law_rule, display: 祖先であることの支持（上位である）}
  ancestor_sup2: {is: law_rule, display: 祖先であることの支持（上位の祖先がある）}
  ancestor_supported: {is: law_rule, display: 祖先であることは支持されている（完備化の、導かれた文は支持される向き）}
"""
F_SUP1 = """  - {is: v_assume, from: ancestor_sup1, to: {is: r_parent, from: var1, to: var2}}
  - {is: v_derive, from: ancestor_sup1, to: {is: r_ancestor_sup1, from: var1, to: var2}}
"""
F_SUP2 = """  - {is: v_assume, from: ancestor_sup2, to: {is: r_parent, from: var1, to: var3}}
  - {is: v_assume, from: ancestor_sup2, to: {is: r_ancestor, from: var3, to: var2}}
  - {is: v_derive, from: ancestor_sup2, to: {is: r_ancestor_sup2, from: var1, to: var2}}
"""
F_CON = """  - {is: v_assume, from: ancestor_supported, to: {is: r_ancestor, from: var1, to: var2}}
  - {is: v_assume, from: ancestor_supported, to: {is: r_ancestor_sup1, from: var1, to: var2, neg: true}}
  - {is: v_assume, from: ancestor_supported, to: {is: r_ancestor_sup2, from: var1, to: var2, neg: true}}
  - {is: v_require, from: ancestor_supported, to: {is: same, from: var1, to: var1, neg: true}}
"""
for name, facts in (("W1_full", F_SUP1 + F_SUP2 + F_CON), ("W1_without_sup2_rule", F_SUP1 + F_CON), ("W1_without_constraint", F_SUP1 + F_SUP2)):
    with tempfile.TemporaryDirectory() as d:
        copy_to(d)
        add_after(d, anc_rel, IND_REL)
        add_after(d, "  ancestor_by_step: {is: law_rule, display: 上位の祖先は祖先}\n", IND_LAW)
        add_after(d, ancestor_law_anchor, facts)
        write_res[name] = run_tc(d)
print(json.dumps(write_res, ensure_ascii=False, indent=1))
res["write"] = write_res
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
