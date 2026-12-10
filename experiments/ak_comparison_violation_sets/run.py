"""実験AK。使い方: python3 -I run.py [CMT のルート]"""
import collections, itertools, json, os, shutil, subprocess, sys, tempfile
import yaml
HERE = os.path.dirname(os.path.abspath(__file__))
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
CONV = {"C0": [], "C1": [("days", "hours"), ("dollar", "yen"), ("euro", "yen")]}
def git(*a):
    r = subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True); return r.stdout if r.returncode == 0 else None
def load_state(rev):
    """rev=None は作業木（HEAD）。軸と、axis: を持つ量の概念を返す。"""
    axes, quant = {}, {}
    if rev is None:
        paths = [os.path.relpath(os.path.join(dp, f), CMT) for dp, _, fs in os.walk(CMT) for f in fs if f.endswith(".yaml")]
        read = lambda p: open(os.path.join(CMT, p), encoding="utf-8").read()
    else:
        paths = (git("ls-tree", "-r", "--name-only", rev) or "").splitlines(); read = lambda p: git("show", f"{rev}:{p}")
    for p in paths:
        if not p.endswith(".yaml") or not (p.startswith("cscl/library/") or p.startswith("exp/src/")) or "/results/" in p: continue
        try: d = yaml.safe_load(read(p))
        except Exception: continue
        if not isinstance(d, dict): continue
        for a, b in (d.get("axes") or {}).items():
            if isinstance(b, dict): axes[a] = b
        stem = os.path.basename(p)[:-5]
        for n, b in (d.get("nodes") or {}).items():
            if isinstance(b, dict) and isinstance(b.get("axis"), str): quant[f"{stem}.{n}"] = b["axis"]
    return axes, quant
def chain(axes, a):
    out = {a}
    while a in axes and axes[a].get("extends"): a = axes[a]["extends"]; out.add(a)
    return out
def related(axes, a, b): return a == b or a in chain(axes, b) or b in chain(axes, a)
def conv_reach(pairs, a, b):
    seen, todo = {a}, [a]
    while todo:
        x = todo.pop()
        for u, v in pairs:
            for s, t in ((u, v), (v, u)):
                if s == x and t not in seen: seen.add(t); todo.append(t)
    return b in seen
def d1(axes, ax): return {(x, y) for x, y in itertools.permutations(ax, 2) if not related(axes, ax[x], ax[y])}
def d3(axes, ax, kind_ax, conv):
    out = set()
    for x, y in itertools.permutations(ax, 2):
        kx, ky = KIND.get(kind_ax[x]), KIND.get(kind_ax[y])
        if kx is None or ky is None: continue
        if kx != ky: out.add((x, y))
        elif ax[x] != ax[y] and not conv_reach(conv, ax[x], ax[y]) and not related(axes, ax[x], ax[y]): out.add((x, y))
    return out
def venn(sets, universe):
    names = list(sets); parts = collections.defaultdict(list)
    for p in universe:
        parts["+".join(n for n in names if p in sets[n]) or "なし"].append(f"{p[0].split('.')[-1]}→{p[1].split('.')[-1]}")
    return {k: dict(count=len(v), examples=sorted(v)[:12]) for k, v in sorted(parts.items())}
res = {}
S1_axes, S1_q = load_state(None); S0_axes, S0_q = load_state("ec0cadb^")
def V_head():
    with tempfile.TemporaryDirectory() as d:
        for item in ("cscl.yaml", "cscl"):
            s = os.path.join(CMT, item); (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
        os.makedirs(os.path.join(d, "exp"))
        for sub in ("src", "tests", "experiments"): shutil.copytree(os.path.join(CMT, "exp", sub), os.path.join(d, "exp", sub), ignore=shutil.ignore_patterns("__pycache__"))
        code = r'''
import contextlib, io, json, sys, collections
sys.path.insert(0, "cscl/bootstrap/type_checker")
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc
    T, O, _ = tc.build()
F = tc.Facts(T.syntax_facts()); tc.evaluate(tc.law_rules(O), F, tc.variables(O))
rel = lambda r: F.by.get(r, set())
def two(r):
    d = collections.defaultdict(set)
    for t in rel(r):
        if len(t) == 2: d[t[0]].add(t[1])
    return d
acc, has = two("r_acc"), two("r_has")
V = sorted((x, y) for x, y in rel("r_candidate") if acc[y] <= has[x] and not acc[y] <= acc[x])
json.dump(V, open(sys.argv[1], "w"))
'''
        out = os.path.join(d, "v.json"); r = subprocess.run([sys.executable, "-I", "-c", code, out], cwd=d, capture_output=True, text=True)
        return json.load(open(out)) if r.returncode == 0 else r.stderr[-300:]
before = json.loads(git("show", "ec0cadb:exp/experiments/results/sys_unit_axis_before.json"))
V0 = [tuple(k[2:].split("→")) for k in before["rows"] if k.startswith("V ")]
V1 = V_head(); print("V1", V1 if isinstance(V1, str) else len(V1), flush=True)
def run_state(name, axes, ax, kind_ax, V):
    out = {}
    for cv, conv in CONV.items():
        uni = list(itertools.permutations(sorted(ax), 2))
        sets = {"D1": d1(axes, ax), "D3": d3(axes, ax, kind_ax, conv)}
        if V is not None:
            Vs = {(a, b) for a, b in V}; sets["D2"] = {p for p in Vs if p[0] in ax and p[1] in ax}
            sets = {k: sets[k] for k in ("D1", "D2", "D3")}
        out[cv] = dict(pairs=len(uni), counts={k: len(v) for k, v in sets.items()}, parts=venn(sets, uni))
    if V is not None: out["V_outside_universe"] = sorted(f"{a}→{b}" for a, b in V if not (a in ax and b in ax))
    res[name] = dict(concepts={k: ax[k] for k in sorted(ax)}, **out); print(name, {c: res[name][c]["counts"] for c in CONV}, flush=True)
kind_from_S1 = {q: S1_q.get(q, S0_q.get(q)) for q in set(S0_q) | set(S1_q)}
run_state("S0", S0_axes, S0_q, {q: kind_from_S1.get(q) for q in S0_q}, V0)
run_state("S1", S1_axes, S1_q, dict(S1_q), V1 if not isinstance(V1, str) else None)
# 合成: S1 に money_usd（dollar）、money_eur（euro）
ax2 = dict(S1_q); ax2.update({"subj.money_usd": "dollar", "subj.money_eur": "euro"}); axes2 = dict(S1_axes)
for a in ("dollar", "euro"): axes2[a] = dict(source="any", value="number", extends="amount")
run_state("S1_plus_usd_eur", axes2, ax2, dict(ax2), None)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
