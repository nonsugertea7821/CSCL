"""実験AA。使い方: python -I run.py"""
import collections, copy, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
SYN = "cscl/library/syntax/syntax.yaml"; TC = "cscl/bootstrap/type_checker/type_checker.py"

Tc, O, Dm, _ = T.check_all()
AX, N = Tc.AX, Tc.N
res = {}

# ---- 0. census ----
def uses(N, axis):
    c = collections.Counter()
    def walk(x, nid):
        if isinstance(x, dict):
            if isinstance(x.get("at"), dict) and axis in x["at"]: c["at"] += 1
            if isinstance(x.get("val"), dict) and axis in x["val"]: c["val"] += 1
            if x.get("axis") == axis and "rel" in x: c["cmp"] += 1
            if x.get("axis") == axis and "rel" not in x: c["axis_field"] += 1
            for v in x.values(): walk(v, nid)
        elif isinstance(x, list):
            for v in x: walk(v, nid)
    for nid, n in N.items(): walk({k: v for k, v in n.items() if k not in ("display", "gloss")}, nid)
    return dict(c)
res["census"] = {a: dict(source=d.get("source"), value=d["value"], extends=d.get("extends"), uses=uses(N, a)) for a, d in AX.items()}
F = T.Facts(Tc.syntax_facts())
res["facts"] = dict(axis=len(F.by.get("axis", ())), value=len(F.by.get("value", ())))

# ---- 4. 案 C: 軸の限定を除いたときの類の数 ----
def strip(x, axis):
    if isinstance(x, dict):
        out = {}
        for k, v in x.items():
            if k in ("at", "val") and isinstance(v, dict):
                v = {a: b for a, b in v.items() if a != axis}
                if not v: continue
            if k == "cmp" and isinstance(v, list):
                v = [c for c in v if not (isinstance(c, dict) and c.get("axis") == axis)]
                if not v: continue
            if k == "axis" and v == axis: continue
            out[k] = strip(v, axis)
        return out
    if isinstance(x, list): return [strip(v, axis) for v in x]
    return x
base = T.sig_classes(N); n0 = len(set(base.values()))
res["classes_with_all_axes"] = n0
res["C_delta"] = {}
for a in AX:
    N2 = {q: strip(n, a) for q, n in N.items()}
    k = len(set(T.sig_classes(N2).values()))
    res["C_delta"][a] = dict(classes_without=k, delta=n0 - k)
# 新しい軸 model を想定: ノード1つ（最初の10個のうち、ほかのノードと式が違うもの）に val: {model: perfect} を足し、類の数が変わるか
N3 = copy.deepcopy(N); q0 = sorted(N3)[0]; N3[q0] = dict(N3[q0], val=dict(N3[q0].get("val") or {}, model="perfect"))
res["C_hypothetical_new_axis"] = dict(node=q0, classes_before=n0, classes_after=len(set(T.sig_classes(N3).values())))
# 別名（式が同じ別ノード）を足したとき、新しい軸の限定が、それを区別する数
N4 = copy.deepcopy(N); N4["twin_of_" + q0] = copy.deepcopy(N[q0]); k1 = len(set(T.sig_classes(N4).values()))
N4["twin_of_" + q0]["val"] = dict(N4["twin_of_" + q0].get("val") or {}, model="stable")
res["C_twin_distinguished_by_new_axis"] = dict(classes_with_exact_twin=k1, classes_after_new_axis_on_twin=len(set(T.sig_classes(N4).values())))

# ---- 複製の準備 ----
def copy_to(d):
    for item in ("cscl", "cscl.yaml", "cscl.sig_class.yaml"):
        s = os.path.join(ROOT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
def run_tc(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, TC)], cwd=d, capture_output=True, text=True)
    n = re.search(r"検査に失敗: (\d+) 件", r.stdout)
    return dict(code=r.returncode, failures=int(n.group(1)) if n else 0, out=[l[:220] for l in r.stdout.strip().splitlines()[:10]], err=r.stderr[-200:])
def sub(path, old, new):
    s = open(path, encoding="utf-8").read(); assert old in s, old
    open(path, "w", encoding="utf-8").write(s.replace(old, new, 1))

# ---- 2. 案 A: 軸をノードとして書く ----
with tempfile.TemporaryDirectory() as d:
    copy_to(d)
    anchor = [l for l in open(os.path.join(d, SYN), encoding="utf-8") if l.startswith("  value: {display: 値")][0]
    lines = "".join(f"  axis_{a}: {{display: 軸（{a}）, extends: axis}}\n" for a in AX)
    sub(os.path.join(d, SYN), anchor, anchor + lines)
    res["A_nodes_extends_axis_only"] = run_tc(d)
print(json.dumps(res["A_nodes_extends_axis_only"], ensure_ascii=False)[:900], flush=True)

# ---- 3. 案 B: 軸の事実にも、同じ式を持つ組の法則を掛ける ----
REFLECT = '''        for _aid, _a in self.AX.items():
            add("axis_source", _aid, str(_a.get("source")))
            add("axis_type", _aid, "bool" if isinstance(_a["value"], list) else str(_a["value"]))
'''
ANCH_CODE = '''        for aid, a in self.AX.items():   # 軸の上下は「下位の軸の値は、上位の軸の上にある」と読み、axis の文に訳す（法則 entail_by_axis が読む）
'''
IND = """  axis_source: {is: law_relation, display: 軸のもとになる関係}
  axis_type: {is: law_relation, display: 軸の値の種類}
  one_axis: {is: law_rule, display: 同じもとの関係と値の種類を持つ軸は、同じ軸（別名として置かない）}
"""
FACTS = """  - {is: v_assume, from: one_axis, to: {is: axis_source, from: var1, to: var3}}
  - {is: v_assume, from: one_axis, to: {is: axis_source, from: var2, to: var3}}
  - {is: v_assume, from: one_axis, to: {is: axis_type, from: var1, to: var4}}
  - {is: v_assume, from: one_axis, to: {is: axis_type, from: var2, to: var4}}
  - {is: v_require, from: one_axis, to: {is: same, from: var1, to: var2}}
"""
with tempfile.TemporaryDirectory() as d:
    copy_to(d)
    sub(os.path.join(d, TC), ANCH_CODE, REFLECT + ANCH_CODE)
    sub(os.path.join(d, SYN), "  assume_neg: {is: law_relation, display: 否定を前提に使う}\n", "  assume_neg: {is: law_relation, display: 否定を前提に使う}\n" + IND)
    sub(os.path.join(d, SYN), "  - {is: v_derive, from: ancestor_by_step, to: {is: r_ancestor, from: var1, to: var2}}\n",
        "  - {is: v_derive, from: ancestor_by_step, to: {is: r_ancestor, from: var1, to: var2}}\n" + FACTS)
    res["B_one_axis_law"] = run_tc(d)
print(json.dumps(res["B_one_axis_law"], ensure_ascii=False)[:900])
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
print(json.dumps({k: res[k] for k in ("census", "facts", "classes_with_all_axes", "C_delta", "C_hypothetical_new_axis", "C_twin_distinguished_by_new_axis")}, ensure_ascii=False, indent=1))
