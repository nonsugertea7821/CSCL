"""実験AD。使い方: python3 -I run.py [CMT のルート]"""
import collections, copy, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
TC = "cscl/bootstrap/type_checker/type_checker.py"; SUBJ = "exp/src/subj.yaml"
res = {}

def copy_cmt(d):
    for item in ("cscl.yaml", "cscl"):
        s = os.path.join(CMT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
    os.makedirs(os.path.join(d, "exp"))
    for sub_ in ("src", "tests", "experiments"):
        shutil.copytree(os.path.join(CMT, "exp", sub_), os.path.join(d, "exp", sub_), ignore=shutil.ignore_patterns("__pycache__"))
def sub(path, old, new):
    s = open(path, encoding="utf-8").read(); assert old in s, old
    open(path, "w", encoding="utf-8").write(s.replace(old, new, 1))
def run_tc(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, TC)], cwd=d, capture_output=True, text=True)
    n = re.search(r"検査に失敗: (\d+) 件", r.stdout)
    lines = [l.replace(d, "<tmp>") for l in r.stdout.splitlines() if l.startswith(" - ")]
    return dict(ok=r.returncode == 0, failures=int(n.group(1)) if n else 0, head=[l[:220] for l in r.stdout.strip().splitlines()[:6]], err=r.stderr[-200:], lines=lines)
CODE = r'''
import contextlib, io, json, sys
sys.path.insert(0, "cscl/bootstrap/type_checker")
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc
    T, O, Dm = tc.build()
json.dump({"N": T.N, "AX": T.AX}, open(sys.argv[1], "w"), ensure_ascii=False, default=str)
'''
YEN = "  yen: {display: 円の量, source: any, value: number, extends: amount}\n"
DOLLAR = "  dollar: {display: ドルの量, source: any, value: number, extends: amount}\n"
EURO = "  euro: {display: ユーロの量, source: any, value: number, extends: amount}\n"
MONEY = "  money: {display: 金額（円）, extends: magnitude, mod: {of: [v_measure, from], with: process}, axis: yen}\n"
MONEY_USD = "  money_usd: {display: 金額（ドル）, extends: magnitude, mod: {of: [v_measure, from], with: process}, axis: dollar}\n"
MONEY_EUR = "  money_eur: {display: 金額（ユーロ）, extends: magnitude, mod: {of: [v_measure, from], with: process}, axis: euro}\n"

def world(extra):
    """extra: 'W0' | 'W1' | 'W2'。実結果（成功/失敗）と、体系（N, AX）を返す。"""
    with tempfile.TemporaryDirectory() as d:
        copy_cmt(d); p = os.path.join(d, SUBJ)
        if extra in ("W1", "W2"):
            sub(p, YEN, YEN + DOLLAR); sub(p, MONEY, MONEY + MONEY_USD)
        if extra == "W2":
            sub(p, DOLLAR, DOLLAR + EURO); sub(p, MONEY_USD, MONEY_USD + MONEY_EUR)
        chk = run_tc(d)
        out = os.path.join(d, "world.json")
        r = subprocess.run([sys.executable, "-I", "-c", CODE, out], cwd=d, capture_output=True, text=True)
        if r.returncode: return chk, None, None, r.stderr[-400:]
        w = json.load(open(out, encoding="utf-8"))
        return chk, w["N"], w["AX"], None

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

KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
CONV = {"dollar": ("yen", 150), "euro": ("yen", 150), "days": ("hours", 24)}
def with_axis_nodes(N, AX, variant):
    W = copy.deepcopy(N); ax = {a: f"axisnode.{a}" for a in AX}
    for a, d in AX.items():
        n = {"extends": "axis", "type": d["value"], "source": d["source"]}
        if d.get("extends"): n["up"] = ax[d["extends"]]
        if variant == 1: n["unit"] = a
        if variant >= 2 and a in KIND: n["kind"] = KIND[a]
        if variant >= 3 and a in CONV and not (a == "euro" and variant < 4):
            to, r = CONV[a]; n["convert"] = {"to": ax[to], "ratio": r}
        W[ax[a]] = n
    return W, ax
def uses_of(N, axis):
    out = set()
    def walk(x, q):
        if isinstance(x, dict):
            if x.get("axis") == axis: out.add(q)
            for k in ("at", "val"):
                if isinstance(x.get(k), dict) and axis in x[k]: out.add(q)
            for v in x.values(): walk(v, q)
        elif isinstance(x, list):
            for v in x: walk(v, q)
    for q, n in N.items(): walk({k: v for k, v in n.items() if k not in ("display", "gloss")}, q)
    return sorted(out)
def groups(cls, members=None):
    g = collections.defaultdict(list)
    for q, k in cls.items(): g[k].append(q)
    return [sorted(v) for v in g.values() if len(v) > 1 and (members is None or all(x in members for x in v))]
def pairs(gs): return sum(len(g) * (len(g) - 1) // 2 for g in gs)

# ---- 0. 実結果（axes: 節の形）と体系の取得 ----
worlds = {}
res["P0"] = {}
for w in ("W0", "W1", "W2"):
    chk, N, AX, err = world(w)
    chk["lines_all"] = chk.pop("lines")
    res["P0"][w] = dict(check=chk, nodes=len(N) if N else None, axes=len(AX) if AX else None, error=err)
    worlds[w] = (N, AX)
    print(w, chk["ok"], chk["failures"], chk["head"][:2], len(N) if N else err, flush=True)

base0 = set(res["P0"]["W0"]["check"]["lines_all"])
for w in res["P0"]:
    c = res["P0"][w]["check"]; L = c.pop("lines_all")
    c["new_vs_W0"] = [l[:260] for l in L if l not in base0]; c["gone_vs_W0"] = len(base0 - set(L))
    print(w, "W0 に無い失敗", len(c["new_vs_W0"]), c["new_vs_W0"][:6], flush=True)

# ---- 1. 軸ノードの形 ----
VARIANTS = {"W0": (0, 1, 2, 3), "W1": (0, 1, 2, 3), "W2": (4,)}
res["P1"] = {}
for w, vs in VARIANTS.items():
    N, AX = worlds[w]
    if N is None: continue
    nominal = sig_classes_ax(N, {})
    res["P1"][w] = dict(nominal=dict(classes=len(set(nominal.values())), bearer_twins=groups(nominal)),
                        bearers={a: uses_of(N, a) for a in AX})
    for v in vs:
        W, ax = with_axis_nodes(N, AX, v)
        c = sig_classes_ax(W, ax); axn = set(ax.values())
        ga = groups(c, axn); go = [g for g in groups(c) if not set(g) <= axn]
        res["P1"][w][f"V{v}"] = dict(classes=len(set(c.values())), axis_twins=ga, axis_twin_pairs=pairs(ga), bearer_twins=go, bearer_twin_pairs=pairs(go))
        print(w, f"V{v}", "軸の組", pairs(ga), "担い手の組", pairs(go), flush=True)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
