"""実験AN。使い方: python3 -I run.py [CMT のルート]（AL の run.py の共通部分を複製している）"""
import collections, contextlib, copy, io, itertools, json, os, random, re, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__))
PART = "am"
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
CONV = {"C0": [], "C1": [("days", "hours"), ("dollar", "yen"), ("euro", "yen")]}
OUT = lambda name, obj: json.dump(obj, open(os.path.join(HERE, "results", name), "w"), ensure_ascii=False, indent=1)

def git(*a):
    r = subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True); return r.stdout if r.returncode == 0 else None
def prepare(rev):
    """CMT の木（rev=None は作業木）を、一時の場所に複製して返す。"""
    d = tempfile.mkdtemp(prefix="al_cmt_")
    if rev is None:
        for item in ("cscl.yaml", "cscl"):
            s = os.path.join(CMT, item); (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
        os.makedirs(os.path.join(d, "exp"))
        for sub in ("src", "tests", "experiments"):
            s = os.path.join(CMT, "exp", sub)
            if os.path.isdir(s): shutil.copytree(s, os.path.join(d, "exp", sub), ignore=shutil.ignore_patterns("__pycache__"))
    else:
        tar = subprocess.run(["git", "-C", CMT, "archive", rev], capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", d], input=tar, check=True)
    return d
def load(d):
    os.chdir(d); sys.path.insert(0, os.path.join(d, "cscl/bootstrap/type_checker"))
    with contextlib.redirect_stdout(io.StringIO()):
        import type_checker as T
        Tc, O, Dm, _ = T.check_all()
    return T, Tc
def errors_of(T, Tc, N):
    Tc.N = N; T.errors.clear(); Tc.check_laws(); return list(T.errors)
def d3_wrong(axes_chain, ax_x, ax_y, conv):
    kx, ky = KIND.get(ax_x), KIND.get(ax_y)
    if kx is None or ky is None: return None
    if kx != ky: return True
    if ax_x == ax_y: return False
    seen, todo = {ax_x}, [ax_x]
    while todo:
        x = todo.pop()
        for u, v in conv:
            for s, t in ((u, v), (v, u)):
                if s == x and t not in seen: seen.add(t); todo.append(t)
    return ax_y not in seen
def detect(T, Tc, N0, Q, axis_of):
    """世界 N0 で、量の概念の全ての順序つきの組 (x, y) を、x の軸で y を比べるプローブで検出する。"""
    base_err = errors_of(T, Tc, N0)
    extra, key = {}, {}
    for y in Q:
        for A in sorted({axis_of[x] for x in Q if x != y and axis_of.get(x)}):
            pid = f"subj.zzprobe{len(extra)}"; key[(y, A)] = pid
            extra[pid] = {"extends": "ontology.magnitude", "mod": [{"of": ["ontology.v_depend", "from"], "with": y, "at": {A: {"gt": 1}}}]}
    errs = errors_of(T, Tc, {**N0, **extra}); new = [e for e in errs if e not in base_err]
    det, other = set(), collections.Counter()
    for e in new:
        law = e.split("（")[0]; m = re.search(r"var2=([^,\s]+), var3=([^,\s]+)", e)
        if "at_axis" in law and m: det.add((m.group(1), m.group(2)))
        else: other[law] += 1
    detected = {(x, y) for x in Q for y in Q if x != y and axis_of.get(x) and (y, axis_of[x]) in key and (y, axis_of[x]) in det}
    return detected, dict(base_errors=len(base_err), probes=len(extra), other_laws=dict(other))


STRICT = {"name": "at_axis_bearer", "display": "軸を持つ概念を限定するとき、限定が値を指定する軸は、その概念が持つ軸（自分の軸かその上位）である"}
def patch_strict(d):
    """候補の法則 at_axis_bearer を、一時の複製の syntax.yaml に足す（CMT 本体は変えない）。"""
    p = os.path.join(d, "cscl/library/syntax/syntax.yaml"); lines = open(p, encoding="utf-8").read().split("\n"); out = []
    for ln in lines:
        out.append(ln)
        if ln.startswith("  at_axis: {is: law_rule"):
            out.append(f"  {STRICT['name']}: {{is: law_rule, display: {STRICT['display']}}}")
        if ln.startswith("  - {is: v_require, from: at_axis, to:"):
            out += [f"  - {{is: v_assume, from: {STRICT['name']}, to: {{is: with, from: var1, to: var2}}}}",
                    f"  - {{is: v_assume, from: {STRICT['name']}, to: {{is: axis, from: var1, to: var3}}}}",
                    f"  - {{is: v_assume, from: {STRICT['name']}, to: {{is: axis, from: var2, to: var4}}}}",
                    f"  - {{is: v_require, from: {STRICT['name']}, to: {{is: r_has, from: var2, to: var3}}}}"]
    open(p, "w", encoding="utf-8").write("\n".join(out))
def detect2(T, Tc, N0, Q, axis_of):
    """法則ごとの検出の集合を返す: {法則: {(x, y)}}。基の世界の違反は引く。"""
    base_err = errors_of(T, Tc, N0)
    extra, key = {}, {}
    for y in Q:
        for A in sorted({axis_of[x] for x in Q if x != y and axis_of.get(x)}):
            pid = f"subj.zzprobe{len(extra)}"; key[(y, A)] = pid
            extra[pid] = {"extends": "ontology.magnitude", "mod": [{"of": ["ontology.v_depend", "from"], "with": y, "at": {A: {"gt": 1}}}]}
    errs = errors_of(T, Tc, {**N0, **extra}); new = [e for e in errs if e not in base_err]
    byl = collections.defaultdict(set)
    for e in new:
        law = e.split("（")[0].replace("法則 ", ""); m = re.search(r"var2=([^,\s]+), var3=([^,\s]+)", e)
        if law in ("at_axis", STRICT["name"]) and m: byl[law].add((m.group(1), m.group(2)))
    out = {}
    for law, det in byl.items():
        out[law] = {(x, y) for x in Q for y in Q if x != y and axis_of.get(x) and (y, axis_of[x]) in det}
    return out, base_err
def am():
    d = prepare(None); patch_strict(d); T, Tc = load(d); N0 = dict(Tc.N)
    for a in ("dollar", "euro"): Tc.AX[a] = {"display": a, "source": "any", "value": "number", "extends": "amount"}
    N_real = dict(N0)
    Q = sorted(q for q, n in N0.items() if isinstance(n.get("axis"), str)); ax = {q: N0[q]["axis"] for q in Q}
    res = {"concepts": ax}
    # AM1: 既存の世界での強い法則の違反（基の世界）
    base = errors_of(T, Tc, N0); res["AM1_base_errors"] = collections.Counter(e.split("（")[0] for e in base)
    res["AM1_base_errors"] = dict(res["AM1_base_errors"]); res["AM1_base_examples"] = [e.replace("\n", " ")[:200] for e in base if STRICT["name"] in e][:12]
    # AM2: プローブの検出（法則ごと）と D3
    det, _ = detect2(T, Tc, N0, Q, ax); res["AM2"] = {}
    for law, s in det.items():
        t = {c: collections.Counter() for c in CONV}
        for x in Q:
            for y in Q:
                if x == y: continue
                for c in CONV:
                    w = d3_wrong(None, ax[x], ax[y], CONV[c]); t[c][f"検出{'あり' if (x, y) in s else 'なし'}・D3 {'誤り' if w else ('誤りでない' if w is False else '適用外')}"] += 1
        res["AM2"][law] = {c: dict(v) for c, v in t.items()}
    # AM3: 各軸を外した世界（AL1 と同じ反事実）での、法則ごとの反例の組
    chain_up = {a: Tc.AX[a].get("extends") for a in Tc.AX}; res["AM3"] = {}
    for A in sorted(set(ax.values())):
        up = chain_up.get(A); N2 = {q: ({k: v for k, v in n.items() if k != "axis"} if (n.get("axis") == A and not up) else (dict(n, axis=up) if n.get("axis") == A else n)) for q, n in N0.items()}
        axis2 = {q: N2[q].get("axis") for q in Q}; det2, _ = detect2(T, Tc, N2, Q, axis2); ent = {}
        for law in sorted(set(det) | set(det2)):
            wit = sorted(det.get(law, set()) - det2.get(law, set()))
            ent[law] = dict(pairs=len(wit), d3_wrong_C0=sum(1 for x, y in wit if d3_wrong(None, ax[x], ax[y], CONV["C0"])), d3_wrong_C1=sum(1 for x, y in wit if d3_wrong(None, ax[x], ax[y], CONV["C1"])),
                            d3_na=sum(1 for x, y in wit if d3_wrong(None, ax[x], ax[y], CONV["C0"]) is None), examples=[f"{x.split('.')[-1]}→{y.split('.')[-1]}" for x, y in wit[:6]])
        res["AM3"][A] = ent; print(A, {l: e["pairs"] for l, e in ent.items()}, flush=True)
    OUT("summary.json", res); print("done", flush=True)
if __name__ == "__main__": am()
