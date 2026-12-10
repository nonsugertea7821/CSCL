"""差分検査（個数の限定・複数の頭）。使い方: PYROOT=<型検査器のあるリポジトリの根> python -I run.py [ケース数]"""
import json, os, random, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
PYROOT = os.environ.get("PYROOT") or ROOT
sys.path.insert(0, os.path.join(PYROOT, "cscl/bootstrap/type_checker")); os.chdir(PYROOT)
import type_checker as T

NREL, NV = 6, 3   # NV: 規則の変数。個数の限定の自由な位置には、Python 側で変数 NV+1 番目を別に使う
N_CASES = int(sys.argv[1]) if len(sys.argv) > 1 else 3000

def gen(rng):
    n = rng.choice([2, 3])
    facts = {(rng.randrange(NREL), rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(1, 7))}
    rules = []
    for _ in range(rng.randrange(1, 5)):
        pos = [("P", rng.randrange(NREL), rng.randrange(NV), rng.randrange(NV)) for _ in range(rng.randrange(1, 3))]
        bound = {v for _, _, x, y in pos for v in (x, y)}
        body = list(pos)
        bl = sorted(bound)
        for _ in range(rng.randrange(0, 3)):
            kind = rng.choice(["N", "N", "Q", "C", "C"])
            if kind == "N":
                body.append(("N", rng.randrange(NREL), rng.choice(bl), rng.choice(bl)))
            elif kind == "C":
                body.append(("C", rng.randrange(NREL), rng.choice(bl), rng.randrange(3)))
            else:
                body.append(("Q", None, rng.choice(bl), rng.choice(bl)))
        head = [(rng.randrange(NREL), rng.choice(bl), rng.choice(bl)) for _ in range(rng.choice([1, 1, 2]))]
        rules.append((body, head))
    return n, sorted(facts), rules

def to_text(n, facts, rules):
    out = ["CASE", f"D {n}"] + [f"F {r} {a} {b}" for r, a, b in facts]
    for body, head in rules:
        out.append("R")
        for k, r, x, y in body:
            out.append(f"Q {x} {y}" if k == "Q" else f"{k} {r} {x} {y}")
        out += [f"H {h[0]} {h[1]} {h[2]}" for h in head] + ["E"]
    return "\n".join(out + ["END"])

def py_eval(n, facts, rules):
    V = {f"var{i+1}" for i in range(NV)}
    V.add(f"var{NV+1}")   # 個数の限定の自由な位置（どの規則でも、ほかには使わない）
    def atom(k, r, x, y):
        if k == "C":
            return {"is": f"r{r}", "from": f"var{x+1}", "to": f"var{NV+1}", "at": {"count": {"le": y}}}
        a = {"is": "same" if k == "Q" else f"r{r}", "from": f"var{x+1}", "to": f"var{y+1}"}
        if k in ("N", "Q"): a["neg"] = True
        return a
    rs = [(f"rule{i}", {"kind": "law_rule", "assume": [atom(*b) for b in body],
                       "derive": [{"is": f"r{h[0]}", "from": f"var{h[1]+1}", "to": f"var{h[2]+1}"} for h in head], "require": [], "govern": []})
          for i, (body, head) in enumerate(rules)]
    F = T.Facts()
    for r, a, b in facts: F.add(f"r{r}", (f"e{a}", f"e{b}"))
    bad = T.evaluate(rs, F, V)
    if bad and bad[0][0] == "strata": return "UNSTRAT"
    got = sorted((int(rel[1:]), int(a[1:]), int(b[1:])) for rel, xs in F.by.items() if rel.startswith("r") for (a, b) in xs)
    return "OK " + ";".join(f"{r},{a},{b}" for r, a, b in got)

if __name__ == "__main__":
    rng = random.Random(20261210)
    cases = [gen(rng) for _ in range(N_CASES)]
    text = "\n".join(to_text(*c) for c in cases) + "\n"
    open(os.path.join(HERE, "results", "cases.txt"), "w").write(text)
    p = subprocess.run(["/root/.elan/bin/lean", "--run", os.path.join(HERE, "Eval.lean")], input=text, capture_output=True, text=True)
    lean = p.stdout.strip().splitlines()
    assert len(lean) == len(cases), (len(lean), len(cases), p.stderr[-300:])
    stat = dict(cases=len(cases), unstrat_py=0, unstrat_lean=0, strat_verdict_mismatch=0, model_mismatch=0, agree=0, stratified=0)
    mism = []
    for i, (c, l) in enumerate(zip(cases, lean)):
        py = py_eval(*c)
        stat["unstrat_py"] += py == "UNSTRAT"; stat["unstrat_lean"] += l == "UNSTRAT"
        if (py == "UNSTRAT") != (l == "UNSTRAT"):
            stat["strat_verdict_mismatch"] += 1; mism.append((i, "verdict", py, l))
        elif py == "UNSTRAT":
            stat["agree"] += 1
        else:
            stat["stratified"] += 1
            if py != l:
                stat["model_mismatch"] += 1; mism.append((i, "model", py, l))
            else:
                stat["agree"] += 1
    stat["mismatches_first5"] = [dict(case=i, kind=k, py=py, lean=l, text=to_text(*cases[i])) for i, k, py, l in mism[:5]]
    print(json.dumps({k: v for k, v in stat.items() if k != "mismatches_first5"}, ensure_ascii=False))
    for m in stat["mismatches_first5"]: print(json.dumps(m, ensure_ascii=False)[:600])
    json.dump(stat, open(os.path.join(HERE, "results", "summary_" + os.path.basename(PYROOT.rstrip("/")) + ".json"), "w"), ensure_ascii=False, indent=1)
