"""実験Y。使い方: python -I run.py"""
import json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
SYN = "cscl/library/syntax/syntax.yaml"; TC = "cscl/bootstrap/type_checker/type_checker.py"

def copy_to(d):
    for item in ("cscl", "cscl.yaml", "cscl.sig_class.yaml"):
        s = os.path.join(ROOT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
def run_tc(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, TC)], cwd=d, capture_output=True, text=True)
    lines = r.stdout.strip().splitlines()
    n = re.search(r"検査に失敗: (\d+) 件", r.stdout)
    return dict(code=r.returncode, failures=int(n.group(1)) if n else 0, out=[l[:200] for l in lines[:6]], err=r.stderr[-300:])
def sub(path, old, new):
    s = open(path, encoding="utf-8").read(); assert old in s, old
    open(path, "w", encoding="utf-8").write(s.replace(old, new, 1))

REFLECT = '''            for _f in l.get("assume") or []:
                _n, _r, _ = atom(_f)
                add("assume_neg_rel" if (_n or counted(_f)) else "assume_rel", lid, _r)
            for _f in l.get("derive") or []:
                add("derive_rel", lid, atom(_f)[1])
'''
IND = """  assume_rel: {is: law_relation, display: 前提に使う関係}
  assume_neg_rel: {is: law_relation, display: 否定か個数の限定で前提に使う関係}
  derive_rel: {is: law_relation, display: 導く関係}
  r_dep_pos: {is: law_relation, display: 肯定の前提として依存する}
  r_dep_neg: {is: law_relation, display: 否定か個数の限定の前提として依存する}
  r_dep_star: {is: law_relation, display: 依存の推移閉包}
  dep_pos: {is: law_rule, display: 肯定の依存}
  dep_neg: {is: law_rule, display: 否定の依存}
  dep_star_pos: {is: law_rule, display: 肯定の依存は依存}
  dep_star_neg: {is: law_rule, display: 否定の依存は依存}
  dep_star_step: {is: law_rule, display: 依存の推移}
  stratifiable: {is: law_rule, display: 否定を通る依存の循環が無い（層別できる）}
"""
FACTS = """  - {is: v_assume, from: dep_pos, to: {is: derive_rel, from: var1, to: var2}}
  - {is: v_assume, from: dep_pos, to: {is: assume_rel, from: var1, to: var3}}
  - {is: v_derive, from: dep_pos, to: {is: r_dep_pos, from: var2, to: var3}}
  - {is: v_assume, from: dep_neg, to: {is: derive_rel, from: var1, to: var2}}
  - {is: v_assume, from: dep_neg, to: {is: assume_neg_rel, from: var1, to: var3}}
  - {is: v_derive, from: dep_neg, to: {is: r_dep_neg, from: var2, to: var3}}
  - {is: v_assume, from: dep_star_pos, to: {is: r_dep_pos, from: var1, to: var2}}
  - {is: v_derive, from: dep_star_pos, to: {is: r_dep_star, from: var1, to: var2}}
  - {is: v_assume, from: dep_star_neg, to: {is: r_dep_neg, from: var1, to: var2}}
  - {is: v_derive, from: dep_star_neg, to: {is: r_dep_star, from: var1, to: var2}}
  - {is: v_assume, from: dep_star_step, to: {is: r_dep_star, from: var1, to: var3}}
  - {is: v_assume, from: dep_star_step, to: {is: r_dep_star, from: var3, to: var2}}
  - {is: v_derive, from: dep_star_step, to: {is: r_dep_star, from: var1, to: var2}}
  - {is: v_assume, from: stratifiable, to: {is: r_dep_neg, from: var1, to: var2}}
  - {is: v_assume, from: stratifiable, to: {is: r_dep_star, from: var2, to: var1}}
  - {is: v_require, from: stratifiable, to: {is: same, from: var1, to: var1, neg: true}}
"""
CYC_IND = "  cyc_test: {is: law_rule, display: 検査用（否定を通る循環を作る）}\n"
CYC_FACTS = """  - {is: v_assume, from: cyc_test, to: {is: r_parent, from: var1, to: var2}}
  - {is: v_assume, from: cyc_test, to: {is: r_ancestor, from: var1, to: var2, neg: true}}
  - {is: v_derive, from: cyc_test, to: {is: r_parent, from: var1, to: var2}}
"""
ANCH_IND = "  assume_neg: {is: law_relation, display: 否定を前提に使う}\n"
ANCH_FACT = "  - {is: v_derive, from: ancestor_by_step, to: {is: r_ancestor, from: var1, to: var2}}\n"
ANCH_CODE = '                add("assume_neg", lid, "true")\n'

def build(d, y1=True, cyc=False):
    copy_to(d)
    if y1:
        sub(os.path.join(d, TC), ANCH_CODE, ANCH_CODE + REFLECT)
        sub(os.path.join(d, SYN), ANCH_IND, ANCH_IND + IND)
        sub(os.path.join(d, SYN), ANCH_FACT, ANCH_FACT + FACTS)
    if cyc:
        sub(os.path.join(d, SYN), ANCH_IND, ANCH_IND + CYC_IND)
        sub(os.path.join(d, SYN), ANCH_FACT, ANCH_FACT + CYC_FACTS)

res = {}
for name, kw in (("base", dict(y1=False)), ("Y1", dict(y1=True)), ("base+cycle", dict(y1=False, cyc=True)), ("Y1+cycle", dict(y1=True, cyc=True))):
    with tempfile.TemporaryDirectory() as d:
        build(d, **kw); res[name] = run_tc(d)
    print(name, res[name]["code"], res[name]["failures"], res[name]["out"][:3], flush=True)

# 感度（Y1 の制約だけを評価）: 検査器の evaluate は、層別できないと、法則の評価の前に止まる。そこで、Y1 の法則だけを evaluate に渡す。
PROBE = r"""
import sys, json
sys.path.insert(0, "cscl/bootstrap/type_checker")
import type_checker as T
Tc, O, Dm, _ = T.check_all()
ids = {"dep_pos","dep_neg","dep_star_pos","dep_star_neg","dep_star_step","stratifiable"}
rules = [(lid, l) for lid, l in T.law_rules(Tc.O) if lid.split(".")[-1] in ids]
F = T.Facts(Tc.syntax_facts())
bad = T.evaluate(rules, F, T.variables(Tc.O))
print(json.dumps({"rules": len(rules), "violations": len(bad), "sample": [str(b[1]) for b in bad[:3]]}, ensure_ascii=False))
"""
for name, cyc in (("Y1_only_evaluate", False), ("Y1+cycle_only_evaluate", True)):
    with tempfile.TemporaryDirectory() as d:
        build(d, y1=True, cyc=cyc)
        r = subprocess.run([sys.executable, "-I", "-c", PROBE], cwd=d, capture_output=True, text=True)
        res[name] = dict(code=r.returncode, out=r.stdout.strip().splitlines()[-1:] , err=r.stderr[-300:])
        print(name, res[name], flush=True)

# v_presume
pres = {}
for f in ("syntax", "en_basic", "ja_basic", "runtime", "std", "structure"):
    for dp, _, fs in os.walk(os.path.join(ROOT, "cscl/library")):
        for fn in fs:
            if fn.endswith(".yaml") and "v_presume" in open(os.path.join(dp, fn), encoding="utf-8").read():
                pres[os.path.relpath(os.path.join(dp, fn), ROOT)] = open(os.path.join(dp, fn), encoding="utf-8").read().count("is: v_presume")
res["presume_files"] = pres
with tempfile.TemporaryDirectory() as d:
    copy_to(d)
    p = os.path.join(d, "cscl/library/std/std.yaml"); s = open(p, encoding="utf-8").read()
    s2 = re.sub(r"\n  - \{is: v_presume[^\n]*", "", s); res["std_presume_removed_lines"] = s.count("\n") - s2.count("\n")
    open(p, "w", encoding="utf-8").write(s2)
    res["presume_removed_std"] = run_tc(d)
print(res["presume_files"], res["presume_removed_std"]["code"], res["presume_removed_std"]["failures"], res["presume_removed_std"]["out"][:3])
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
