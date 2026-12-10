"""実験AB。使い方: python -I run.py [CMT のルート]"""
import collections, contextlib, io, json, os, shutil, subprocess, sys, tempfile
import yaml
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
res = {}

# ---- 1. HEAD の軸の定義 ----
files = {"ontology": "cscl/library/ontology/ontology.yaml", "subj": "exp/src/subj.yaml"}
axes = {}
for layer, p in files.items():
    for a, d in (yaml.safe_load(open(os.path.join(CMT, p), encoding="utf-8")).get("axes") or {}).items():
        axes[a] = dict(layer=layer, source=d.get("source"), value=d["value"], extends=d.get("extends"))
res["axes_head"] = axes
res["axes_by_layer"] = dict(collections.Counter(a["layer"] for a in axes.values()))
# extends の木
roots = [a for a, d in axes.items() if not d["extends"]]
children = collections.defaultdict(list)
for a, d in axes.items():
    if d["extends"]: children[d["extends"]].append(a)
res["extends_tree"] = {r: children.get(r, []) for r in roots if children.get(r)}
res["extends_max_depth"] = 1 if children else 0
# 同じ (source, value, extends) の組: 軸の定義が同じ（法則 one_axis に、extends を足した形）
grp = collections.defaultdict(list)
for a, d in axes.items(): grp[(d["source"], json.dumps(d["value"]), d["extends"])].append(a)
res["same_definition_groups"] = {f"{k[0]}|{k[1]}|{k[2]}": v for k, v in grp.items() if len(v) > 1}
res["same_definition_pairs"] = sum(len(v) * (len(v) - 1) // 2 for v in grp.values())

# ---- 2. CMT の体系を build して、ノードの軸への参照と、軸ごとの区別（構造の類の差）----
with tempfile.TemporaryDirectory() as tmp:
    for item in ("cscl.yaml", "cscl"):
        s = os.path.join(CMT, item)
        (shutil.copytree(s, os.path.join(tmp, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(tmp, item)))
    os.makedirs(os.path.join(tmp, "exp"))
    shutil.copytree(os.path.join(CMT, "exp/src"), os.path.join(tmp, "exp/src"), ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(os.path.join(CMT, "exp/tests"), os.path.join(tmp, "exp/tests"))
    code = r'''
import contextlib, io, json, sys, collections
sys.path.insert(0, "cscl/bootstrap/type_checker")
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc
    T, O, Dm = tc.build()
N = dict(T.N); AX = T.AX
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
def uses(axis):
    c = collections.Counter()
    def walk(x):
        if isinstance(x, dict):
            if isinstance(x.get("at"), dict) and axis in x["at"]: c["at"] += 1
            if isinstance(x.get("val"), dict) and axis in x["val"]: c["val"] += 1
            if x.get("axis") == axis and "rel" in x: c["cmp"] += 1
            if x.get("axis") == axis and "rel" not in x: c["axis_field"] += 1
            for v in x.values(): walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    for n in N.values(): walk({k: v for k, v in n.items() if k not in ("display", "gloss")})
    return dict(c)
n0 = len(set(tc.sig_classes(N).values()))
out = {"nodes": len(N), "classes": n0, "axes": {}}
for a in AX:
    k = len(set(tc.sig_classes({q: strip(n, a) for q, n in N.items()}).values()))
    out["axes"][a] = {"uses": uses(a), "classes_without": k, "delta": n0 - k}
print(json.dumps(out, ensure_ascii=False))
'''
    p = subprocess.run([sys.executable, "-I", "-c", code], cwd=tmp, capture_output=True, text=True)
    res["cmt_world"] = json.loads(p.stdout.strip().splitlines()[-1]) if p.returncode == 0 else dict(error=p.stderr[-400:])

# ---- 3. 履歴: 軸の名前が、はじめて現れた commit ----
def sh(*a): return subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True).stdout
paths = ["spec/ontology.yaml", "cscl/library/ontology/ontology.yaml", "cscl/library/ontology.yaml", "exp/src/subj.yaml", "cscl/trial/full4.yaml"]
commits = [l.split(" ", 2) for l in sh("log", "--reverse", "--format=%h %ad %s", "--date=short", "--", *paths).splitlines()]
first, last_axes, changes = {}, None, []
for h, d, s in commits:
    cur = {}
    for p in paths:
        t = sh("show", f"{h}:{p}")
        if not t.strip(): continue
        try: y = yaml.safe_load(t)
        except Exception: continue
        if isinstance(y, dict) and isinstance(y.get("axes"), dict): cur.update({a: p for a in y["axes"]})
    added = sorted(set(cur) - set(last_axes or {})) if last_axes is not None else sorted(cur)
    removed = sorted(set(last_axes or {}) - set(cur))
    for a in added: first.setdefault(a, (h, d, s[:90]))
    if added or removed: changes.append(dict(commit=h, date=d, added=added, removed=removed, title=s[:90]))
    if cur: last_axes = cur
res["history_first_appearance"] = {a: dict(commit=h, date=d, title=s) for a, (h, d, s) in first.items()}
res["history_changes"] = changes
res["history_commits_examined"] = len(commits)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
print(json.dumps({k: res[k] for k in ("axes_by_layer", "extends_tree", "same_definition_groups", "same_definition_pairs", "cmt_world", "history_first_appearance")}, ensure_ascii=False, indent=1))
