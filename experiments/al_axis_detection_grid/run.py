"""実験AL。使い方: python3 -I run.py <al1|al1h|al2|al2abs> [CMT のルート]"""
import collections, contextlib, copy, io, itertools, json, os, random, re, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__))
PART = sys.argv[1] if len(sys.argv) > 1 else "al2abs"
CMT = os.path.abspath(sys.argv[4] if PART == "_world" and len(sys.argv) > 4 else (sys.argv[2] if PART != "_world" and len(sys.argv) > 2 else "/home/user/cmt"))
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

def al1():
    T, Tc = load(prepare(None)); N0 = dict(Tc.N)
    Q = sorted(q for q, n in N0.items() if isinstance(n.get("axis"), str)); ax_head = {q: N0[q]["axis"] for q in Q}
    chain_up = {a: Tc.AX[a].get("extends") for a in Tc.AX}
    det_head, info = detect(T, Tc, N0, Q, ax_head); res = {"info_head": info, "concepts": ax_head, "detected_head": len(det_head)}
    def label(x, y, c): return d3_wrong(None, ax_head[x], ax_head[y], CONV[c])
    table = {}
    for c in CONV:
        t = collections.Counter()
        for x in Q:
            for y in Q:
                if x == y: continue
                w = label(x, y, c); d = (x, y) in det_head
                t[f"検出{'あり' if d else 'なし'}・D3 {'誤り' if w else ('誤りでない' if w is False else '適用外')}"] += 1
        table[c] = dict(t)
    res["table_head"] = table; res["axes"] = {}
    for A in sorted(set(ax_head.values())):
        up = chain_up.get(A); N2 = {q: ({k: v for k, v in n.items() if k != "axis"} if (n.get("axis") == A and not up) else (dict(n, axis=up) if n.get("axis") == A else n)) for q, n in N0.items()}
        axis2 = {q: N2[q].get("axis") for q in Q}
        det2, info2 = detect(T, Tc, N2, Q, axis2)
        wit = sorted(det_head - det2); rev = sorted(det2 - det_head)
        ent = dict(bearers=sorted(q for q in Q if ax_head[q] == A), parent=up, witness_pairs=len(wit), reverse_pairs=len(rev), info_without=info2)
        for c in CONV:
            ent[c] = dict(witness_d3_wrong=sum(1 for x, y in wit if label(x, y, c)), witness_d3_not_wrong=sum(1 for x, y in wit if label(x, y, c) is False), witness_d3_na=sum(1 for x, y in wit if label(x, y, c) is None))
        ent["witness_examples"] = [f"{x.split('.')[-1]}→{y.split('.')[-1]}" for x, y in wit[:10]]
        res["axes"][A] = ent; print(A, ent["witness_pairs"], ent["C0"], flush=True)
    OUT("al1.json", res)

def world_job(rev, out):
    T, Tc = load(prepare(rev)); N0 = dict(Tc.N)
    Q = sorted(q for q, n in N0.items() if isinstance(n.get("axis"), str)); axis_of = {q: N0[q]["axis"] for q in Q}
    det, info = detect(T, Tc, N0, Q, axis_of)
    json.dump(dict(axis_of=axis_of, detected=sorted(det), info=info, has_at_axis=any("at_axis" in str(x) for x in [Tc.G.get("laws", [])])), open(out, "w"))
def al1h():
    tmp = tempfile.mkdtemp(); outs = {}
    for name, rev in (("before", "ec0cadb^"), ("after", "ec0cadb")):
        outs[name] = os.path.join(tmp, name + ".json")
        r = subprocess.run([sys.executable, "-I", os.path.abspath(__file__), "_world", rev, outs[name], CMT], capture_output=True, text=True); print(name, r.returncode, r.stderr[-200:], flush=True)
    b, a = [json.load(open(outs[k])) for k in ("before", "after")]
    common = sorted(set(b["axis_of"]) & set(a["axis_of"]))
    # 前後で同じ概念の組だけ。軸は各世界の軸でプローブを作ったものの検出なので、組 (x, y) の検出を比べる
    db = {tuple(p) for p in b["detected"] if p[0] in common and p[1] in common}; da = {tuple(p) for p in a["detected"] if p[0] in common and p[1] in common}
    wit = sorted(da - db); back = sorted(db - da)
    res = dict(common_concepts=len(common), pairs=len(common) * (len(common) - 1), detected_before=len(db), detected_after=len(da), pass_to_fail=len(wit), fail_to_pass=len(back), info_before=b["info"], info_after=a["info"])
    for c in CONV:
        lab = lambda x, y: d3_wrong(None, a["axis_of"][x], a["axis_of"][y], CONV[c])
        res[c] = dict(wrong=sum(1 for x, y in wit if lab(x, y)), not_wrong=sum(1 for x, y in wit if lab(x, y) is False), na=sum(1 for x, y in wit if lab(x, y) is None))
    res["examples"] = [f"{x.split('.')[-1]}→{y.split('.')[-1]}" for x, y in wit[:15]]
    OUT("al1h.json", res); print(res, flush=True)

def atoms(node, N):
    refs, lits = [], []
    def walk(x):
        if isinstance(x, dict):
            for k in sorted(x):
                if k in ("display", "gloss"): continue
                walk(x[k])
        elif isinstance(x, list):
            for v in x: walk(v)
        elif isinstance(x, str): (refs if x in N else lits).append(x)
        elif isinstance(x, (int, float, bool)): lits.append(repr(x))
    walk(node); return refs, lits
def sgn(n): return "-" if n < 0 else ("0" if n == 0 else "+")
def al2():
    T, Tc = load(prepare(None)); N0 = dict(Tc.N); Tc.AX["zq"] = {"display": "新しい軸", "source": "any", "value": "number", "extends": "amount"}
    base_id = "subj.money"; base = N0[base_id]
    def e1(n): n["mod"][0]["with"] = "subj.person"
    def e2(n): n["mod"][0]["of"][0] = "ontology.v_depend"
    def e3(n): n["mod"][0]["of"][1] = "to"
    def e4(n): n["mod"][0]["neg"] = True
    def e5(n): n["mod"][0]["at"] = {"count": {"gt": 1}}
    def e6(n): n["mod"][0].pop("with", None)
    def e7(n): n["mod"].append({"of": ["syntax.v_measure", "from"], "with": "subj.person"})
    E = [("with宛先", e1), ("動詞宛先", e2), ("位置", e3), ("neg", e4), ("at", e5), ("with落とす", e6), ("2つ目mod", e7)]
    subsets = [()] + [(i,) for i in range(7)] + list(itertools.combinations(range(7), 2))
    vid = "subj.zzvariant"; base_err = errors_of(T, Tc, N0); rows = []
    rb, lb = atoms(base, N0)
    for arm in ("軸は元のまま", "新しい軸 zq"):
        for sub in subsets:
            v = copy.deepcopy(base); v["display"] = f"変種{len(rows)}"   # 事後の修正: 表示語を変える（法則 unique_in_domain が、全変種の表示語が基と同じことで落ちていた。表示語は構造の比較から除かれる）
            for i in sub: E[i][1](v)
            if arm != "軸は元のまま": v["axis"] = "zq"
            rv, lv = atoms(v, N0); cr, cl = collections.Counter(rb), collections.Counter(lb)
            addr, remr = collections.Counter(rv) - cr, cr - collections.Counter(rb if False else rv)
            addl, reml = collections.Counter(lv) - cl, cl - collections.Counter(lv)
            cell = f"参照置換{int(bool(addr and remr))}・参照数差{sgn(len(rv) - len(rb))}・リテラル置換{int(bool(addl and reml))}・リテラル数差{sgn(len(lv) - len(lb))}"
            Nv = {**N0, vid: v}; row = dict(arm=arm, edits=[E[i][0] for i in sub], cell=cell, d_refs=len(rv) - len(rb), d_lits=len(lv) - len(lb))
            try:
                cls = T.sig_classes(Nv); row["twin_of_base"] = cls[vid] == cls[base_id]
                errs = errors_of(T, Tc, Nv); new = [e for e in errs if e not in base_err]
                row["new_violations"] = dict(collections.Counter(e.split("（")[0] for e in new))
            except Exception as ex: row["exception"] = repr(ex)[:160]
            rows.append(row); print(len(rows), arm, row["edits"], cell, row.get("twin_of_base"), row.get("new_violations", row.get("exception")), flush=True)
    cells = collections.defaultdict(lambda: dict(variants=0, twin=0, exc=0, laws=collections.Counter()))
    for r in rows:
        c = cells[r["cell"]]; c["variants"] += 1; c["twin"] += bool(r.get("twin_of_base")); c["exc"] += "exception" in r
        for k, n in r.get("new_violations", {}).items(): c["laws"][k] += 1
    OUT("al2.json", dict(base=base_id, baseline_errors=len(base_err), rows=rows, cells={k: dict(v, laws=dict(v["laws"])) for k, v in sorted(cells.items())}))

def classes(lits, refs):
    n = len(lits); cl = [(tuple(lits[i]), len(refs[i])) for i in range(n)]; ids = {k: j for j, k in enumerate(sorted(set(cl), key=repr))}; cl = [ids[k] for k in cl]
    while True:
        keys = [(cl[i], tuple(cl[r] for r in refs[i])) for i in range(n)]; ids = {k: j for j, k in enumerate(sorted(set(keys), key=repr))}; new = [ids[k] for k in keys]
        if len(set(new)) == len(set(cl)): return new
        cl = new
def twin_naive(lits, refs, x, y):
    n = len(lits); R = {(a, b) for a in range(n) for b in range(n)}; ch = True
    while ch:
        ch = False
        for (a, b) in list(R):
            ok = lits[a] == lits[b] and len(refs[a]) == len(refs[b]) and all((p, q) in R for p, q in zip(refs[a], refs[b]))
            if not ok: R.discard((a, b)); ch = True
    return (x, y) in R
def al2abs():
    rng = random.Random(20261210); cells = collections.defaultdict(lambda: dict(trials=0, distinguished=0, mismatches=0)); skipped = collections.Counter()
    for _ in range(3000):
        n = rng.randint(6, 8); lits = [[rng.randint(0, 1) for _ in range(rng.randint(0, 2))] for _ in range(n)]; refs = [[rng.randrange(n) for _ in range(rng.randint(0, 2))] for _ in range(n)]
        cl = classes(lits, refs)
        for x in range(n):
            for rk in ("none", "to_twin", "to_nontwin"):
                for dR in (-1, 0, 1, 3):
                    for lc in (0, 1):
                        for dL in (-1, 0, 1, 3):
                            ly, ry = list(lits[x]), list(refs[x]); ok = True
                            if rk != "none":
                                if not ry: ok = False
                                else:
                                    a = ry[0]; cand = [b for b in range(n) if b != a and ((cl[b] == cl[a]) == (rk == "to_twin"))]
                                    if cand: ry[0] = rng.choice(cand)
                                    else: ok = False
                            if ok and dR < 0:
                                if len(ry) < 2 and rk != "none" or not ry: ok = False
                                else: ry = ry[:-1]
                            if ok and dR > 0: ry += [rng.randrange(n) for _ in range(dR)]
                            if ok and lc:
                                if not ly: ok = False
                                else: ly[0] = 1 - ly[0] if ly[0] in (0, 1) else ly[0] + 1
                            if ok and dL < 0:
                                if (not ly) or (len(ly) < 2 and lc): ok = False
                                else: ly = ly[:-1]
                            if ok and dL > 0: ly += [rng.randint(0, 1) for _ in range(dL)]
                            if not ok: skipped[f"{rk}/{dR}/{lc}/{dL}"] += 1; continue
                            L2, R2 = lits + [ly], refs + [ry]
                            real = not twin_naive(L2, R2, x, n)
                            pred = (ly != lits[x]) or (len(ry) != len(refs[x])) or any(cl[a] != cl[b] for a, b in zip(refs[x], ry))
                            c = cells[f"宛先{rk}・参照数差{dR:+d}・リテラル値置換{lc}・リテラル数差{dL:+d}"]; c["trials"] += 1; c["distinguished"] += real; c["mismatches"] += (real != pred)
    OUT("al2abs.json", dict(systems=3000, cells=dict(sorted(cells.items())), skipped_cells=len(skipped), total_trials=sum(c["trials"] for c in cells.values()), total_mismatches=sum(c["mismatches"] for c in cells.values())))
    print("trials", sum(c["trials"] for c in cells.values()), "mismatches", sum(c["mismatches"] for c in cells.values()))

if __name__ == "__main__":
    if PART == "_world": world_job(sys.argv[2], sys.argv[3]); sys.exit()
    {"al1": al1, "al1h": al1h, "al2": al2, "al2abs": al2abs}[PART]()
