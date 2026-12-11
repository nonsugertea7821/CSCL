"""手順 B（218 件の地位の census と、他の法則から導けるかの検査）。使い方: python3 -I experiments/law_status/run_b.py → results/summary_b.json。判定はしない。
「導ける」: 法則 L を除く他の全ての法則（導く規則も求める規則も、前提が成り立てば頭が成り立つ規則）を、L の前提を凍結した事実に前向きに適用し、
same の等号の併合（同値関係）を含めて不動点まで閉じたとき、L の求める文が全て成り立つこと。前提に否定・個数（at）を持つ法則は、規則として使わない。"""
import contextlib, io, itertools, json, sys
from collections import Counter, defaultdict
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc
    T, O, _ = tc.build()
LAWS, VARS = O["laws"], set(tc.variables(O))
short = tc.short
SIMPLE = lambda a: isinstance(a, dict) and set(a) <= {"is", "from", "to", "neg"} and not isinstance(a.get("from"), dict) and not isinstance(a.get("to"), dict)

class UF:
    def __init__(s): s.p = {}
    def f(s, x):
        s.p.setdefault(x, x)
        while s.p[x] != x:
            s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b):
        a, b = s.f(a), s.f(b)
        if a == b: return False
        s.p[a] = b; return True

def atoms(l, k): return l[k]
def usable_rule(l):
    """規則として使えるか: 前提が全て否定・個数なし、頭が肯定"""
    return l["kind"] == "law_rule" and all(SIMPLE(a) and not a.get("neg") for a in l["assume"]) and bool(l["assume"])
def heads(l): return [a for a in l["derive"] + l["require"] if SIMPLE(a) and not a.get("neg")]

def chase(goal_law, rules):
    """goal_law の前提を凍結し、rules を不動点まで適用する。戻り値: (導けたか, 発火した規則)"""
    ren = {}
    def frz(t):
        if t is None: return None
        if t in VARS: return ren.setdefault(t, "c_" + t)
        return t
    uf = UF(); F = set(); fired = set()
    def add(rel, a, b):
        if rel == "same":
            if b is None: return False
            return uf.u(a, b)
        key = (rel, uf.f(a) if a is not None else None, uf.f(b) if b is not None else None)
        if key in F: return False
        F.add(key); return True
    for a in goal_law["assume"]: add(short(a["is"]), frz(a.get("from")), frz(a.get("to")))
    byrel = lambda: defaultdict(list)
    for _ in range(200):
        changed = False
        idx = defaultdict(list)
        for (r, a, b) in F: idx[r].append((uf.f(a) if a is not None else None, uf.f(b) if b is not None else None))
        for rid, rl in rules:
            def match(i, env):
                if i == len(rl["assume"]): yield dict(env); return
                at = rl["assume"][i]; rel = short(at["is"]); x, y = at.get("from"), at.get("to")
                if rel == "same":
                    cands = [(c, d) for c in list(env.values()) + [t for t in () ] for d in ()]  # same は、束縛済みの2項を等号で比べる
                    xs = env.get(x, x if x not in VARS else None); ys = env.get(y, y if y not in VARS else None)
                    if xs is not None and ys is not None:
                        if uf.f(xs) == uf.f(ys): yield from match(i + 1, env)
                    return
                for (c, d) in idx.get(rel, []):
                    e = dict(env); ok = True
                    for t, v in ((x, c), (y, d)):
                        if t is None: ok = ok and v is None
                        elif t in VARS:
                            if t in e and uf.f(e[t]) != uf.f(v if v is not None else "∅"): ok = False
                            else: e.setdefault(t, v)
                        else: ok = ok and v is not None and uf.f(t) == uf.f(v)
                    if ok: yield from match(i + 1, e)
            for env in list(match(0, {})):
                for h in heads(rl):
                    x, y = h.get("from"), h.get("to")
                    sub = lambda t: None if t is None else (env.get(t) if t in VARS else t)
                    sx, sy = sub(x), sub(y)
                    if (x in VARS and sx is None) or (y in VARS and sy is None): continue   # 頭の変数が前提にない（使わない）
                    if add(short(h["is"]), sx, sy): changed = True; fired.add(rid)
        if not changed or len(F) > 5000: break
    for r in goal_law["require"]:
        if not SIMPLE(r) or r.get("neg"): return None, fired
        rel, a, b = short(r["is"]), frz(r.get("from")), frz(r.get("to"))
        if rel == "same":
            if uf.f(a) != uf.f(b): return False, fired
        elif (rel, uf.f(a) if a is not None else None, uf.f(b) if b is not None else None) not in {(r2, a2, b2) for (r2, a2, b2) in F} and (rel, a, b) not in F:
            return False, fired
    return True, fired

if __name__ == "__main__":
    cls = {}
    for i, l in LAWS.items():
        cls[i] = "law_given" if l["kind"] == "law_given" else ("求める文がある規則" if l["require"] else "導くだけの規則")
    cnt = Counter(cls.values())
    rules_all = [(i, l) for i, l in LAWS.items() if usable_rule(l)]
    res = {}
    for i, l in LAWS.items():
        if cls[i] != "求める文がある規則": continue
        if not (all(SIMPLE(a) and not a.get("neg") for a in l["assume"]) and bool(l["assume"])):
            res[i] = {"結果": "前提に否定・個数を持つ（検査の対象外）"}; continue
        ok, fired = chase(l, [(j, m) for j, m in rules_all if j != i])
        res[i] = {"結果": {True: "導けた", False: "導けなかった", None: "求める文に否定を持つ（検査の対象外）"}[ok], "発火した規則": sorted(fired)}
    # 対照: 検査の計算が動いているか。各法則の複製（別名の法則）を規則に加えたら、導けるはず。変数名を付け替えた複製も使う
    control = {}
    for i, l in LAWS.items():
        if i not in res or res[i]["結果"] not in ("導けなかった",): continue
        dup = json.loads(json.dumps(l))
        rn = {v: "var" + str(k) for k, v in enumerate(sorted({t for k in ("assume", "derive", "require") for a in l[k] for t in (a.get("from"), a.get("to")) if t in VARS}), 1)}
        for k in ("assume", "derive", "require"):
            for a in dup[k]:
                for e in ("from", "to"):
                    if a.get(e) in rn: a[e] = rn[a[e]]
        ok, _ = chase(l, [(j, m) for j, m in rules_all if j != i] + [("複製_" + i, dup)])
        control[i] = ok
    summary = {"全法則": len(LAWS), "地位の分類": dict(cnt), "規則として使える法則": len(rules_all),
               "求める文がある規則の結果": dict(Counter(v["結果"] for v in res.values())), "対照（複製を足すと導けた数／対象数）": [sum(1 for v in control.values() if v), len(control)], "対照で導けなかった法則": [k for k, v in control.items() if not v], "法則ごと": res}
    (Path(__file__).resolve().parent / "results").mkdir(exist_ok=True)
    (Path(__file__).resolve().parent / "results" / "summary_b.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1), encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "法則ごと"}, ensure_ascii=False))
