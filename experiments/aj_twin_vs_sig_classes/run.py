"""実験AJ。使い方: python3 -I experiments/aj_twin_vs_sig_classes/run.py"""
import collections, itertools, json, os, random, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker")); os.chdir(ROOT)
import type_checker as T
LEAN = "/root/.elan/bin/lean"
rnd = random.Random(0)
def gen(family):
    n = rnd.randint(2, 7)
    lit = [rnd.randint(0, 2) for _ in range(n)]
    maxr = 1 if family == "A" else 3
    refs = [[rnd.randrange(n) for _ in range(rnd.randint(0, maxr))] for _ in range(n)]
    return lit, refs
cases = [(f, *gen(f)) for f in ("O", "M", "A") for _ in range(1000)]
def py_pairs(family, lit, refs):
    n = len(lit)
    if family == "O": N = {f"n{i}": {"lit": lit[i], "refs": {f"r{k}": f"n{j}" for k, j in enumerate(refs[i])}} for i in range(n)}
    else: N = {f"n{i}": {"lit": lit[i], "refs": [f"n{j}" for j in refs[i]]} for i in range(n)}
    c = T.sig_classes(N)
    return sorted((i, j) for i in range(n) for j in range(i + 1, n) if c[f"n{i}"] == c[f"n{j}"])
def lean_run(depth_of):
    body = open(os.path.join(HERE, "Eval.lean"), encoding="utf-8").read() + "\n"
    for idx, (f, lit, refs) in enumerate(cases):
        L = "#[" + ",".join(map(str, lit)) + "]"
        R = "#[" + ",".join("#[" + ",".join(map(str, r)) + "]" for r in refs) + "]"
        body += f"#eval s!\"{idx}:{{pairsB {L} {R} {depth_of(len(lit))}}}\"\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as fh: fh.write(body); p = fh.name
    r = subprocess.run([LEAN, p], capture_output=True, text=True); os.unlink(p)
    out = {}
    for line in r.stdout.splitlines():
        m = re.match(r'"?(\d+):\[(.*)\]"?$', line.strip())
        if m: out[int(m.group(1))] = sorted((int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", m.group(2)))
    return out, r.stderr[-300:]
lean_n, e1 = lean_run(lambda n: n); lean_2n, e2 = lean_run(lambda n: 2 * n)
print("lean 出力", len(lean_n), len(lean_2n), e1[:100], e2[:100], flush=True)
res = {"counts": {}, "mismatch_examples": {}, "depth_n_vs_2n_mismatch": sum(lean_n.get(i) != lean_2n.get(i) for i in range(len(cases)))}
for fam in ("O", "M", "A"):
    idx = [i for i, c in enumerate(cases) if c[0] == fam]; mis = []
    for i in idx:
        f, lit, refs = cases[i]
        if lean_n.get(i) != py_pairs(f, lit, refs): mis.append(i)
    perm = 0
    for i in mis:
        _, lit, refs = cases[i]
        if any(a != b and sorted(refs[a]) == sorted(refs[b]) and lit[a] == lit[b] for a in range(len(lit)) for b in range(len(lit))): perm += 1
    res["counts"][fam] = dict(systems=len(idx), pairs_lean=sum(len(lean_n.get(i, [])) for i in idx), mismatch_systems=len(mis),
                               mismatch_with_permuted_refs=perm)
    res["mismatch_examples"][fam] = [dict(case=i, lit=cases[i][1], refs=cases[i][2], lean=lean_n.get(i), py=py_pairs(*cases[i])) for i in mis[:5]]
    print(fam, res["counts"][fam], flush=True)
# ---- 追加の確認: 多重集合の双模倣を、参照の全ての並べ替えで素朴に計算し、sig_classes（M 族）と比べる ----
def naive_multiset_twins(lit, refs):
    n = len(lit); R = {(i, j) for i in range(n) for j in range(n)}
    while True:
        bad = set()
        for (i, j) in R:
            if lit[i] != lit[j] or len(refs[i]) != len(refs[j]): bad.add((i, j)); continue
            if not any(all((a, b) in R for a, b in zip(refs[i], pm)) for pm in itertools.permutations(refs[j])): bad.add((i, j))
        if not bad: return sorted((i, j) for (i, j) in R if i < j)
        R -= bad
extra = dict(systems=0, mismatch_vs_sig_classes=0)
for i, (f, lit, refs) in enumerate(cases):
    if f != "M": continue
    extra["systems"] += 1
    if naive_multiset_twins(lit, refs) != py_pairs("M", lit, refs): extra["mismatch_vs_sig_classes"] += 1
extra["lean_pairs_subset_of_py"] = all(set(lean_n.get(i, [])) <= set(py_pairs("M", *cases[i][1:])) for i, c in enumerate(cases) if c[0] == "M")
res["naive_multiset_vs_sig_classes_M"] = extra; print("追加", extra, flush=True)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
