"""実験AG。使い方: python3 -I run.py [CMT のルート]"""
import collections, copy, json, os, subprocess, sys
import yaml
HERE = os.path.dirname(os.path.abspath(__file__))
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
COMMITS = ["a2a993b", "f53c8f3", "8d32e6c", "ac8ac33", "ec0cadb"]   # a2a993b は追加（5軸が最初に現れた commit。理由は commit のメッセージ）
def git(*a):
    r = subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None
def world(rev):
    files = git("ls-tree", "-r", "--name-only", rev)
    if files is None: return None
    nodes, axes, srcs = {}, {}, []
    for p in files.splitlines():
        if not p.endswith(".yaml") or not (p.startswith("cscl/library/") or p.startswith("exp/src/") or p.startswith("spec/")): continue
        if "/experiments/" in p or "/results/" in p: continue
        txt = git("show", f"{rev}:{p}")
        try: d = yaml.safe_load(txt)
        except Exception: continue
        if not isinstance(d, dict): continue
        stem = os.path.basename(p)[:-5]
        for a, b in (d.get("axes") or {}).items():
            if isinstance(b, dict): axes[a] = b
        for n, b in (d.get("nodes") or {}).items():
            if isinstance(b, dict): nodes[f"{stem}.{n}"] = b; srcs.append((n, f"{stem}.{n}"))
    byname = collections.defaultdict(list)
    for n, i in srcs: byname[n].append(i)
    uniq = {n: v[0] for n, v in byname.items() if len(v) == 1}
    def res(x):
        if isinstance(x, str): return uniq.get(x, x)
        if isinstance(x, dict): return {k: res(v) for k, v in x.items()}
        if isinstance(x, list): return [res(v) for v in x]
        return x
    return dict(N={i: res(b) for i, b in nodes.items()}, AX=axes)
def classes(N, axnode=None):
    axnode = axnode or {}; drop = ("display", "gloss"); cls = {q: 0 for q in N}
    def canon(x, parent=None):
        if isinstance(x, str): return f"<{cls[x]}>" if x in N else json.dumps(x, ensure_ascii=False)
        if isinstance(x, dict):
            items = []
            for k, v in x.items():
                if k == "axis" and isinstance(v, str) and v in axnode: items.append(f'"axis":<{cls[axnode[v]]}>'); continue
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
def strip(x, a):
    if isinstance(x, dict):
        out = {}
        for k, v in x.items():
            if k in ("at", "val") and isinstance(v, dict):
                v = {p: q for p, q in v.items() if p != a}
                if not v: continue
            if k == "cmp" and isinstance(v, list):
                v = [c for c in v if not (isinstance(c, dict) and c.get("axis") == a)]
                if not v: continue
            if k == "axis" and v == a: continue
            out[k] = strip(v, a)
        return out
    if isinstance(x, list): return [strip(v, a) for v in x]
    return x
def rename(x, a, b):
    if isinstance(x, dict):
        out = {}
        for k, v in x.items():
            if k in ("at", "val") and isinstance(v, dict): v = {(b if p == a else p): q for p, q in v.items()}
            if k == "axis" and v == a: v = b
            out[k] = rename(v, a, b)
        return out
    if isinstance(x, list): return [rename(v, a, b) for v in x]
    return x
def uses(body, a):
    hit = [False]
    def walk(x):
        if isinstance(x, dict):
            if x.get("axis") == a: hit[0] = True
            for k in ("at", "val"):
                if isinstance(x.get(k), dict) and a in x[k]: hit[0] = True
            for v in x.values(): walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    walk(body); return hit[0]
def axis_nodes(AX, N):
    W = dict(N); ax = {a: f"axisnode.{a}" for a in AX}
    for a, d in AX.items():
        n = {"extends": "axis", "type": d.get("value") if isinstance(d.get("value"), str) else "enum", "source": d.get("source")}
        if d.get("extends") in ax: n["up"] = ax[d["extends"]]
        W[ax[a]] = n
    return W, ax
def collisions(N, c1, N2):
    c2 = classes(N2); ks = sorted(N)
    return [(x, y) for i, x in enumerate(ks) for y in ks[i + 1:] if c1[x] != c1[y] and c2[x] == c2[y]]
res = {}
for c in COMMITS:
    after, before = world(c), world(c + "^")
    r = dict(before_ok=before is not None and bool(before["N"]), after_nodes=len(after["N"]) if after else None, before_nodes=len(before["N"]) if before else None,
             before_axes=sorted(before["AX"]) if before else [], after_axes=sorted(after["AX"]) if after else [], axes={})
    if not after: res[c] = r; continue
    bN = before["N"] if before else {}; bA = before["AX"] if before else {}
    added = [a for a in after["AX"] if a not in bA]
    c1 = classes(after["N"]); W, ax = axis_nodes(after["AX"], after["N"]); cax = classes(W, ax)
    for A in added:
        bearers = [q for q, b in after["N"].items() if uses(b, A)]
        changed = [q for q in bearers if bN.get(q) != after["N"][q]]
        twins = sorted(B for B in bA if cax[ax[B]] == cax[ax[A]])
        N3 = {q: strip(b, A) for q, b in after["N"].items()}
        nec = collisions(after["N"], c1, N3)
        nec_changed = [p for p in nec if p[0] in changed or p[1] in changed]
        col = {}
        for B in bA:
            if isinstance(bA[B].get("value"), type(after["AX"][A].get("value"))) and bA[B].get("value") == after["AX"][A].get("value"):
                col[B] = len(collisions(after["N"], c1, {q: rename(b, A, B) for q, b in after["N"].items()}))
        r["axes"][A] = dict(value=after["AX"][A].get("value"), source=after["AX"][A].get("source"), up=after["AX"][A].get("extends"), bearers=len(bearers), bearers_changed=len(changed),
                            twin_with_existing_axes=twins, necessary_pairs=len(nec), necessary_pairs_with_changed=len(nec_changed), necessary_examples=nec[:3], collisions_with_existing=col)
    res[c] = r
    print(c, {a: (v["bearers"], v["bearers_changed"], v["twin_with_existing_axes"], v["necessary_pairs"], v["necessary_pairs_with_changed"], v["collisions_with_existing"]) for a, v in r["axes"].items()}, flush=True)
# ---- 対照（追加）: 最後の commit の世界で、すべての軸の「除くと同じ式になる組」を数える。0 ばかりが計算の誤りでないことの確認 ----
w = world(COMMITS[-1]); cc = classes(w["N"]); ctrl = {}
for A in w["AX"]:
    ctrl[A] = dict(bearers=sum(uses(b, A) for b in w["N"].values()), necessary_pairs=len(collisions(w["N"], cc, {q: strip(b, A) for q, b in w["N"].items()})))
res["control_last_world"] = dict(nodes=len(w["N"]), axes=ctrl); print("対照", ctrl, flush=True)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
