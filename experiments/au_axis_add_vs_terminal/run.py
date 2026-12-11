"""実験AU。使い方: python3 -I experiments/au_axis_add_vs_terminal/run.py [CMT のルート]
結果は results/summary.json。判定はしない。"""
import collections, copy, itertools, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
TC = "cscl/bootstrap/type_checker/type_checker.py"; SUBJ = "exp/src/subj.yaml"

# ---- 世界の取得（実験AD と同じ手順）----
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
def world(name):
    with tempfile.TemporaryDirectory() as d:
        copy_cmt(d); p = os.path.join(d, SUBJ)
        if name == "W2":
            sub(p, YEN, YEN + DOLLAR + EURO); sub(p, MONEY, MONEY + MONEY_USD + MONEY_EUR)
        out = os.path.join(d, "world.json")
        r = subprocess.run([sys.executable, "-I", "-c", CODE, out], cwd=d, capture_output=True, text=True)
        assert r.returncode == 0, r.stderr[-400:]
        w = json.load(open(out, encoding="utf-8"))
        return w["N"], w["AX"]

# ---- 軸の形ごとの、軸の要素の識別（トークン）----
KIND = {"yen": "money", "dollar": "money", "euro": "money", "sai": "age", "cm": "length", "people": "persons", "days": "duration", "hours": "duration"}
CONV = {"dollar": "yen", "euro": "yen", "days": "hours"}
def tokens(form, AX):
    """軸名 → 軸の要素の識別。同じ識別の軸は、概念の式の中で見分けられない。"""
    def n0(a, seen=()):
        d = AX[a]; up = d.get("extends")
        return ("N", json.dumps(d.get("value"), default=str), d.get("source"), n0(up) if up in AX and up not in seen else None)
    out = {}
    for a in AX:
        if form == "S": out[a] = ("name", a)
        elif form == "N0": out[a] = n0(a)
        elif form == "N1": out[a] = (n0(a), ("lit", a))
        elif form == "I0": out[a] = ("I",)
        elif form == "I1": out[a] = ("I", KIND.get(a, a))
        elif form == "I2": out[a] = ("I", KIND.get(a, a), ("conv", KIND.get(CONV[a], CONV[a])) if a in CONV else None)
    return {a: json.dumps(t, default=str, ensure_ascii=False) for a, t in out.items()}
FORMS = ["S", "N0", "N1", "I0", "I1", "I2"]

def classes(N, tok):
    """構造の類（type_checker.sig_classes と同じ反復）。軸名（`axis` の値と、`at`・`val` の鍵）を tok[軸名] に置き換える。tok に無い軸名はそのまま。"""
    drop = ("display", "gloss"); cls = {q: 0 for q in N}
    def canon(x, parent=None):
        if isinstance(x, str): return f"<{cls[x]}>" if x in N else json.dumps(x, ensure_ascii=False)
        if isinstance(x, dict):
            items = []
            for k, v in x.items():
                if k == "axis" and isinstance(v, str) and v in tok:
                    items.append(f'"axis":{tok[v]}'); continue
                kk = tok[k] if (parent in ("at", "val") and k in tok) else json.dumps(k)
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
def pairs(cls):
    g = collections.defaultdict(list)
    for q, c in cls.items(): g[c].append(q)
    return {tuple(sorted(p)) for v in g.values() for p in itertools.combinations(v, 2)}

def remove_axis(N, A):
    """軸 A の使い（`axis: A`、`at`・`val` の鍵 A）を、全ノードから除く。"""
    M = copy.deepcopy(N)
    def strip(x, parent=None):
        if isinstance(x, dict):
            y = {}
            for k, v in x.items():
                if k == "axis" and v == A: continue
                if parent in ("at", "val") and k == A: continue
                y[k] = strip(v, k)
            return y
        if isinstance(x, list): return [strip(v, parent) for v in x]
        return x
    out = {}
    for q, n in M.items():
        m = strip(n)
        for key in ("at", "val"):
            if key in m and m[key] == {}: del m[key]
        out[q] = m
    return out
def users(N, A):
    def uses(x, parent=None):
        if isinstance(x, dict): return any((k == "axis" and v == A) or (parent in ("at", "val") and k == A) or uses(v, k) for k, v in x.items())
        if isinstance(x, list): return any(uses(v, parent) for v in x)
        return False
    return sorted(q for q, n in N.items() if uses(n))

def measure(name, N, AX):
    res = {"nodes": len(N), "axes": len(AX), "users": {a: users(N, a) for a in AX}, "forms": {}}
    base = pairs(classes(N, tokens("S", AX)))
    res["pairs_S"] = len(base)
    for f in FORMS:
        tok = tokens(f, AX); W = classes(N, tok); P = pairs(W)
        grp = collections.defaultdict(list)
        for a, t in tok.items(): grp[t].append(a)
        r = {"axis_tokens": len(grp), "axis_groups": sorted(sorted(v) for v in grp.values() if len(v) > 1),
             "concept_pairs": len(P), "lost_vs_S": sorted(map(list, P - base))[:20], "lost_vs_S_n": len(P - base), "gained_vs_S_n": len(base - P),
             "per_axis": {}}
        for A in AX:
            if not users(N, A): continue
            Wm = classes(remove_axis(N, A), {a: t for a, t in tok.items() if a != A})
            coll = classes(N, {**tok, A: '"⊥"'})                      # A の識別だけを、どの軸とも同じ定数に置く（使いは残す）
            Pa, Pm, Pc = P, pairs(Wm), pairs(coll)
            refined = Pm - Pa                                          # A を使うと区別できる組（除くと同じ類、使うと別の類）
            by_tok = Pc - Pa                                           # そのうち、A の識別を定数にすると同じ類になる組（識別が終点）
            r["per_axis"][A] = {"refined": len(refined), "due_to_token": len(by_tok), "due_to_structure_only": len(refined - by_tok),
                                "token_is_new": all(tok[A] != tok[b] for b in AX if b != A),
                                "same_token_as": sorted(b for b in AX if b != A and tok[b] == tok[A])}
        res["forms"][f] = r
    return res

if __name__ == "__main__":
    out = {}
    for w in ("W0", "W2"):
        N, AX = world(w); out[w] = measure(w, N, AX)
        print(w, out[w]["nodes"], out[w]["axes"], {f: (r["axis_tokens"], r["lost_vs_S_n"]) for f, r in out[w]["forms"].items()}, flush=True)
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
