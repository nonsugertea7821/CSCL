"""実験AC。使い方: python3 -I experiments/ac_axis_as_concept/run.py"""
import collections, copy, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
SYN = "cscl/library/syntax/syntax.yaml"; ONT = "cscl/library/ontology/ontology.yaml"; TC = "cscl/bootstrap/type_checker/type_checker.py"
Tc, O, Dm, _ = T.check_all()
AX, N = Tc.AX, Tc.N
res = {}

def copy_to(d):
    for item in ("cscl", "cscl.yaml", "cscl.sig_class.yaml"):
        s = os.path.join(ROOT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
def sub(path, old, new):
    s = open(path, encoding="utf-8").read(); assert old in s, old
    open(path, "w", encoding="utf-8").write(s.replace(old, new, 1))
def run_tc(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, TC)], cwd=d, capture_output=True, text=True)
    n = re.search(r"検査に失敗: (\d+) 件", r.stdout)
    lines = [l for l in r.stdout.splitlines() if l.startswith(" - ")]
    laws = collections.Counter(re.match(r" - 法則 (\w+)", l).group(1) for l in lines if re.match(r" - 法則 (\w+)", l))
    pairs = collections.defaultdict(set)
    for l in lines:
        m = re.match(r" - 法則 (\w+).*var1=([\w.]+), var2=([\w.]+)", l)
        if m: pairs[m.group(1)].add(tuple(sorted((m.group(2), m.group(3)))))
    return dict(ok=r.returncode == 0, failures=int(n.group(1)) if n else 0, by_law=dict(laws),
                pairs={k: sorted(v) for k, v in pairs.items()}, other=[l[:200] for l in lines if not l.startswith(" - 法則")][:8],
                out_head=[l[:200] for l in r.stdout.strip().splitlines()[:3]], err=r.stderr[-300:])

NUM = ["count", "amount", "ratio", "order"]
ANCH = [l for l in open(SYN, encoding="utf-8") if l.startswith("  value: {display: 値")][0]
def axis_line(a, source=False):
    t = "literal" if AX[a]["value"] == "literal" else "number"
    src = f", source: {AX[a]['source']}" if source else ""
    return f"  axis_{a}: {{display: 軸（{a}）, extends: axis, mod: {{of: [v_compose, to], with: {t}}}{src}}}\n"
F1 = "".join(axis_line(a) for a in ("count", "amount", "ratio", "order", "text"))
F2 = "".join(axis_line(a, True) for a in ("count", "amount", "ratio", "order", "text"))
ENUM = ("  truth_value: {display: 真偽の値, extends: value, values: [true, false]}\n"
        "  model_value: {display: モデルの選び方の値, extends: value, values: [perfect, stable]}\n"
        "  axis_truth: {display: 軸（truth）, extends: axis, mod: {of: [v_compose, to], with: truth_value}, source: refer}\n"
        "  axis_model: {display: 軸（model）, extends: axis, mod: {of: [v_compose, to], with: model_value}, source: refer}\n")

# ---- 1. 定義の形 ----
res["P1"] = {}
for name, body in (("F1", F1), ("F2", F2), ("F3", F2 + ENUM)):
    with tempfile.TemporaryDirectory() as d:
        copy_to(d); sub(os.path.join(d, SYN), ANCH, ANCH + body)
        res["P1"][name] = run_tc(d)
    print(name, res["P1"][name]["ok"], res["P1"][name]["failures"], res["P1"][name]["by_law"], res["P1"][name]["other"][:2], flush=True)

# ---- 2. 統合 ----
def sig_classes_ax(N, axnode):
    drop = ("display", "gloss"); cls = {q: 0 for q in N}
    def canon(x, parent=None):
        if isinstance(x, str): return f"<{cls[x]}>" if x in N else json.dumps(x, ensure_ascii=False)
        if isinstance(x, dict):
            items = []
            for k, v in x.items():
                if k == "axis" and isinstance(v, str) and v in axnode:
                    items.append(f'"axis":<{cls[axnode[v]]}>'); continue
                kk = f"<{cls[axnode[k]]}>" if (parent in ("at", "val") and k in axnode) else json.dumps(k)
                items.append(f"{kk}:{canon(v, k)}")
            return "{" + ",".join(sorted(items)) + "}"
        if isinstance(x, list): return "[" + ",".join(sorted(canon(v, parent) for v in x)) + "]"
        return json.dumps(x, default=str)
    n = 1
    while True:
        keys = {q: (cls[q], canon({k: v for k, v in N[q].items() if k not in drop})) for q in N}
        ids = {k: i for i, k in enumerate(sorted(set(keys.values())))}
        cls = {q: ids[keys[q]] for q in N}
        if len(ids) == n: return cls
        n = len(ids)

def axis_node(a, src, t):
    return {"display": f"軸（{a}）", "extends": "syntax.axis", "mod": [{"of": ["ontology.v_compose", "to"], "with": t}], "source": src}
def world():
    W = copy.deepcopy(N); ax = {}
    for a, d in AX.items():
        t = {"number": "syntax.number", "literal": "syntax.literal"}.get(d["value"]) if isinstance(d["value"], str) else "syntax.truth_value"
        if a == "truth": W["syntax.truth_value"] = {"display": "真偽の値", "extends": "syntax.value", "values": [True, False]}
        W[f"syntax.axis_{a}"] = axis_node(a, d["source"], t); ax[a] = f"syntax.axis_{a}"
    W["syntax.model_value"] = {"display": "モデルの選び方の値", "extends": "syntax.value", "values": ["perfect", "stable"]}
    W["syntax.axis_model"] = axis_node("model", "refer", "syntax.model_value"); ax["model"] = "syntax.axis_model"
    W["syntax.perfect_world"] = {"display": "完全モデルを選ぶ世界", "extends": "syntax.world", "val": {"model": "perfect"}}
    W["syntax.stable_world"] = {"display": "安定モデルを選ぶ世界", "extends": "syntax.world", "val": {"model": "stable"}}
    return W, ax

def twins(W, ax):
    c = sig_classes_ax(W, ax); g = collections.defaultdict(list)
    for q, k in c.items(): g[k].append(q)
    axn = set(ax.values()) | {"syntax.truth_value", "syntax.model_value"}
    allg = [sorted(v) for v in g.values() if len(v) > 1]
    return dict(classes=len(set(c.values())), nodes=len(W),
                twins_axis=[x for x in allg if set(x) <= axn], twins_other=[x for x in allg if not set(x) <= axn])
def T1():
    W, ax = world()
    for q in ("syntax.axis_model", "syntax.model_value"): del W[q]
    del ax["model"]
    for q in ("syntax.perfect_world", "syntax.stable_world"): W[q] = dict(W[q], val={})
    for q in ("syntax.perfect_world", "syntax.stable_world"): del W[q]["val"]
    return W, ax
def T2(perfect_to):
    W, ax = world()
    for q in ("syntax.axis_model", "syntax.model_value"): del W[q]
    del ax["model"]
    W["syntax.perfect_world"] = dict(W["syntax.perfect_world"], val={"truth": perfect_to})
    W["syntax.stable_world"] = dict(W["syntax.stable_world"], val={"truth": not perfect_to})
    return W, ax
def T3():
    W, ax = world(); del W["syntax.axis_amount"]; ax["amount"] = ax["count"]; return W, ax
res["P2"] = {"T0": twins(*world()), "T1": twins(*T1()), "T2a": twins(*T2(False)), "T2b": twins(*T2(True)), "T3": twins(*T3())}
for k, v in res["P2"].items(): print(k, v["classes"], v["twins_axis"], v["twins_other"], flush=True)

# ---- 3. 実結果との照合（axes: 節の形） ----
MODEL_AX = "  model: {display: モデルの選び方, source: refer, value: [perfect, stable]}\n"
PW = ("  perfect_world: {display: 完全モデルを選ぶ世界, extends: world, val: {model: perfect}}\n"
      "  stable_world: {display: 安定モデルを選ぶ世界, extends: world, val: {model: stable}}\n")
CW = "  closed_world: {display: 閉世界（書かれていない文は偽）, extends: world, val: {truth: false}}\n"
ORD = "  order: {display: 順番, source: after, value: number}\n"
def real(name, f_pw):
    with tempfile.TemporaryDirectory() as d:
        copy_to(d)
        if name != "ax0":
            sub(os.path.join(d, ONT), ORD, ORD + (MODEL_AX if name == "ax1" else ""))
            sub(os.path.join(d, SYN), CW, CW + f_pw)
        return run_tc(d)
res["P3"] = {}
res["P3"]["ax1"] = real("ax1", PW)
res["P3"]["ax2"] = real("ax2", PW.replace("val: {model: perfect}", "").replace("val: {model: stable}", "").replace(", }", "}"))
res["P3"]["ax3_perfect_false"] = real("ax3", PW.replace("model: perfect", "truth: false").replace("model: stable", "truth: true"))
res["P3"]["ax3_perfect_true"] = real("ax3", PW.replace("model: perfect", "truth: true").replace("model: stable", "truth: false"))
for k, v in res["P3"].items(): print(k, v["ok"], v["failures"], v["by_law"], v["pairs"].get("one_name"), flush=True)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
