"""実験E（README.md の手順）。使い方: python run.py <lean の実行ファイル> <出力ディレクトリ>"""
import glob
import itertools
import json
import subprocess
import sys
from pathlib import Path

import yaml
import z3

LEAN = sys.argv[1]
OUT = Path(sys.argv[2]).resolve()
(OUT / "lean").mkdir(parents=True, exist_ok=True)
ROOT = Path(__file__).resolve().parents[2]
BASE = ["same", "above", "exists", "refer", "depend", "part", "after", "involve"]
LNAME = {"exists": "ex"}
ARITY = {b: (1 if b == "exists" else 2) for b in BASE}
MAXN = 4
TIMEOUT = 120


# ---------- 法則の読み込み（実験Cと同じ） ----------
def load_laws():
    laws = {}
    for f in sorted(glob.glob(str(ROOT / "cscl/library/*/*.yaml"))):
        d = yaml.safe_load(open(f, encoding="utf-8"))
        for fa in d.get("facts") or []:
            if isinstance(fa, dict) and fa.get("is") in ("v_assume", "v_require", "v_derive"):
                L = laws.setdefault(fa["from"], {"assume": [], "concl": []})
                (L["assume"] if fa["is"] == "v_assume" else L["concl"]).append(fa["to"])
    out = {}
    for n, L in laws.items():
        rs = {a.get("is") for a in L["assume"] + L["concl"]}
        if rs <= set(BASE):
            out[n] = {"assume": [norm(a) for a in L["assume"]], "concl": [norm(a) for a in L["concl"]], "false": False}
    return out


def norm(a):
    return {"rel": a["is"], "args": [a[s] for s in ("from", "to") if s in a], "neg": bool(a.get("neg"))}


def A(rel, *args, neg=False):
    return {"rel": rel, "args": list(args), "neg": neg}


PROPS = {
    "B1": {"assume": [A("exists", "a")], "concl": [A("part", "a", "a")], "false": False},
    "B2": {"assume": [], "concl": [A("part", "a", "a")], "false": False},
    "B3": {"assume": [A("depend", "a", "b"), A("depend", "b", "c")], "concl": [A("depend", "a", "c")], "false": False},
    "B4": {"assume": [A("depend", "s", "c"), A("part", "z", "s"), A("part", "z", "c")], "concl": [], "false": True},
    "B5": {"assume": [A("after", "a", "a")], "concl": [], "false": True},
    "B6": {"assume": [A("depend", "a", "b")], "concl": [A("exists", "a")], "false": False},
    "B7": {"assume": [A("involve", "a", "b")], "concl": [A("exists", "a")], "false": False},
}


def vars_of(F):
    vs = []
    for a in F["assume"] + F["concl"]:
        for x in a["args"]:
            if x not in vs:
                vs.append(x)
    return vs


# ---------- Lean の式 ----------
def lv(x):
    return "v_" + str(x)


def l_atom(a, finite):
    s = f"{LNAME.get(a['rel'], a['rel'])} {' '.join(lv(x) for x in a['args'])}"
    if finite:
        s = f"({s} = true)"
    else:
        s = f"({s})"
    return f"(¬ {s})" if a["neg"] else s


def l_formula(F, finite=False, n=None):
    vs = vars_of(F)
    pre = " ∧ ".join(l_atom(a, finite) for a in F["assume"]) or "True"
    if F["false"]:
        con = "False"
    else:
        con = " ∧ ".join(l_atom(a, finite) for a in F["concl"]) or "True"
    body = f"({pre}) → ({con})"
    if not vs:
        return body
    ty = f"Fin {n}" if finite else "α"
    return f"(∀ {' '.join(lv(x) for x in vs)} : {ty}, {body})"


SIG = "(α : Type) (same above refer depend part after involve : α → α → Prop) (ex : α → Prop)"


def lean_run(src, name):
    p = OUT / "lean" / f"{name}.lean"
    p.write_text(src, encoding="utf-8")
    try:
        r = subprocess.run([LEAN, str(p)], capture_output=True, text=True, timeout=TIMEOUT)
        return r.returncode == 0, (r.stdout + r.stderr)[-2000:]
    except subprocess.TimeoutExpired:
        return False, "timeout"


def try_prove(hyps, goal, neg, name):
    hs = " ".join(f"(h{i} : {l_formula(h)})" for i, h in enumerate(hyps))
    g = l_formula(goal)
    if neg:
        g = f"¬ {g}"
    src = f"set_option maxHeartbeats 1000000\ntheorem t {SIG} {hs} : {g} := by grind\n"
    ok, log = lean_run(src, name)
    return ok


# ---------- Z3 によるモデルの探索 ----------
def z_atom(T, a, env):
    t = T[a["rel"]][tuple(env[x] for x in a["args"])]
    return z3.Not(t) if a["neg"] else t


def z_holds(T, F, n):
    vs = vars_of(F)
    cs = []
    for vals in itertools.product(range(n), repeat=len(vs)):
        env = dict(zip(vs, vals))
        pre = z3.And([z_atom(T, a, env) for a in F["assume"]]) if F["assume"] else z3.BoolVal(True)
        con = z3.BoolVal(False) if F["false"] else (z3.And([z_atom(T, a, env) for a in F["concl"]]) if F["concl"] else z3.BoolVal(True))
        cs.append(z3.Implies(pre, con))
    return z3.And(cs) if cs else z3.BoolVal(True)


def find_model(true_fs, false_fs, nonempty=False):
    for n in range(1, MAXN + 1):
        T = {b: {k: z3.Bool(f"{b}_{'_'.join(map(str, k))}") for k in itertools.product(range(n), repeat=ARITY[b])} for b in BASE}
        s = z3.Solver()
        for F in true_fs:
            s.add(z_holds(T, F, n))
        for F in false_fs:
            s.add(z3.Not(z_holds(T, F, n)))
        if nonempty:
            for b in BASE:
                s.add(z3.Or(list(T[b].values())))
        if s.check() == z3.sat:
            m = s.model()
            tab = {b: sorted(k for k, v in T[b].items() if z3.is_true(m.eval(v, model_completion=True))) for b in BASE}
            return n, tab
    return None, None


def lean_model(n, tab, true_fs, false_fs, name):
    defs = []
    for b in BASE:
        nm = LNAME.get(b, b)
        if ARITY[b] == 1:
            lst = ", ".join(str(k[0]) for k in tab[b])
            defs.append(f"def {nm} (a : Fin {n}) : Bool := ([{lst}] : List Nat).contains a.val")
        else:
            lst = ", ".join(f"({k[0]}, {k[1]})" for k in tab[b])
            defs.append(f"def {nm} (a b : Fin {n}) : Bool := ([{lst}] : List (Nat × Nat)).contains (a.val, b.val)")
    ex = [f"example : {l_formula(F, True, n)} := by decide" for F in true_fs]
    ex += [f"example : ¬ {l_formula(F, True, n)} := by decide" for F in false_fs]
    src = f"namespace M\n" + "\n".join(defs) + "\n" + "\n".join(ex) + "\nend M\n"
    ok, log = lean_run(src, name)
    return ok


def model_case(true_fs, false_fs, name, nonempty=False):
    n, tab = find_model(true_fs, false_fs, nonempty)
    if n is None:
        return {"found": False, "max_size_searched": MAXN}
    ok = lean_model(n, tab, true_fs, false_fs, name)
    return {"found": True, "size": n, "lean_verified": ok, "tables": {b: [list(k) for k in v] for b, v in tab.items() if v}}


def classify(S, P, name):
    r = {"theorem": try_prove(S, P, False, f"{name}_prove"),
         "refuted": try_prove(S, P, True, f"{name}_refute"),
         "model_with_P": model_case(S + [P], [], f"{name}_modelP"),
         "model_with_notP": model_case(S, [P], f"{name}_modelNotP")}
    vp = r["model_with_P"].get("found") and r["model_with_P"].get("lean_verified")
    vn = r["model_with_notP"].get("found") and r["model_with_notP"].get("lean_verified")
    if r["theorem"]:
        r["class"] = "定理"
    elif r["refuted"]:
        r["class"] = "矛盾（否定が定理）"
    elif vp and vn:
        r["class"] = "独立"
    else:
        r["class"] = "判定できない"
    return r


laws = load_laws()
names = list(laws)
C = [laws[k] for k in names]
res = {"laws": {k: l_formula(laws[k]) for k in names}, "K": {}, "M": {}, "B": {}}
res["K"]["K1"] = model_case(C, [], "K1")
res["K"]["K2"] = model_case(C, [], "K2", nonempty=True)
for k in names:
    S = [laws[j] for j in names if j != k]
    res["M"][k] = classify(S, laws[k], f"M_{k}")
    print("M", k, res["M"][k]["class"], flush=True)
for k, P in PROPS.items():
    res["B"][k] = {"formula": l_formula(P), **classify(C, P, f"B_{k}")}
    print("B", k, res["B"][k]["class"], flush=True)
(OUT / "results.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")


def mtxt(m):
    if not m.get("found"):
        return f"なし（要素数{m['max_size_searched']}まで）"
    return f"要素数{m['size']}、Lean の検証 {'通過' if m['lean_verified'] else '失敗'}"


md = ["# 実験E 結果（自動生成。解釈は含まない）\n", "## K. 整合性",
      f"- K1（C のモデル）: {mtxt(res['K']['K1'])}", f"- K2（8つの関係がどれも空でない C のモデル）: {mtxt(res['K']['K2'])}", "",
      "## M. 公理の最小性（各法則 L を、残り9件 S に対して分類）", "| 法則 | 式 | grind で証明 | 否定を証明 | S ∪ {L} のモデル | S ∪ {¬L} のモデル | 分類 |", "|---|---|---|---|---|---|---|"]
for k in names:
    r = res["M"][k]
    md.append(f"| {k} | `{res['laws'][k]}` | {'通る' if r['theorem'] else '通らない'} | {'通る' if r['refuted'] else '通らない'} | {mtxt(r['model_with_P'])} | {mtxt(r['model_with_notP'])} | {r['class']} |")
md += ["", "## B. BFO の性質（C に対して分類）", "| 記号 | 式 | grind で証明 | 否定を証明 | C ∪ {P} のモデル | C ∪ {¬P} のモデル | 分類 |", "|---|---|---|---|---|---|---|"]
for k, r in res["B"].items():
    md.append(f"| {k} | `{r['formula']}` | {'通る' if r['theorem'] else '通らない'} | {'通る' if r['refuted'] else '通らない'} | {mtxt(r['model_with_P'])} | {mtxt(r['model_with_notP'])} | {r['class']} |")
(OUT / "results.md").write_text("\n".join(md) + "\n", encoding="utf-8")
print("\n".join(md))
