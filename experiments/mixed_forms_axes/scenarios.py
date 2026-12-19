"""（#277 軸 2）変更シナリオ S1〜S5 を、現行ライブラリ（#269 のブランチ）の状態に当て、案ごとに「保守する人が手で書く・直す行」と
その差分（git diff --no-index --numstat）、検査の結果（違反・導く文の一致・個体の数・時間）を記録する。
使い方: python3 scenarios.py <ライブラリのルート（#269 のブランチ）> <出力ディレクトリ>"""
import sys, os, re, json, glob, subprocess, collections, shutil, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from world import *
ROOT, OUT = sys.argv[1], sys.argv[2]
os.makedirs(OUT + "/diff", exist_ok=True)
T, orig_src, patched_src = load_checker(ROOT)
TT, O, Dm = T.build(); V = T.variables(O) | {"rel_r"}
W0 = World(T, T.law_rules(O), list(TT.syntax_facts()), V)
DECL = {"incl", "comp_l", "comp_m", "comp_t"}

# ---- 関係・法則の置き場所（ライブラリのファイル）
home, lhome = {}, {}
for p in sorted(glob.glob(ROOT + "/cscl/library/*/*.yaml")):
    rel = os.path.relpath(p, ROOT)
    for ln in open(p, encoding="utf-8"):
        m = re.match(r"^  ([A-Za-z0-9_]+):", ln)
        if m: home.setdefault(m.group(1), rel)
        m = re.search(r"from: ([A-Za-z0-9_]+),", ln)
        if m: lhome.setdefault(m.group(1), rel)
def H(r): return home.get(r, "cscl/library/syntax/syntax.yaml")

VARS = ["V0 基準", "V1 案1 共有", "V2 案1 層ごと", "V3 案2", "V4 案3 1段", "V5 案3 2段"]

class St:
    """ライブラリの 1 つの状態: 世界（法則と文）、橋渡しの宣言（案ごと）、文の置き場所。"""
    def __init__(self, w, decl, sent_file=None):
        self.w, self.decl = w, decl
        self.sent_file = dict(sent_file or {})
        self.ar = w.arities(); self.lv = w.levels(); self.heads = w.heads()
        self.rels = sorted(r for r in self.ar if r not in DECL and self.ar[r] & {1, 2, 3} and r not in V)
        self.base = sorted(r for r in self.rels if r not in self.heads)
    def arity(self, r): return max(self.ar[r])
    def sentences(self, r): return [(rel, a) for rel, a in self.w.facts if rel == r]

def initial_decl(s0):
    return {"V1": {r for r in s0.rels if s0.lv[r] == 0}, "V2": {r: s0.lv[r] for r in s0.rels},
            "V3": set(s0.base), "V4": set(s0.base)}

# ---- 手で書く行（案ごと）。(ファイル, 変更理由の集合, 行) の並び
def hand(v, s):
    out = []
    if v == "V1":
        for r in sorted(s.decl["V1"]): out.append((H(r), frozenset({"範囲"}), f"  - {{is: bridged{s.arity(r)}, from: {r}}}"))
    elif v == "V2":
        for r, L in sorted(s.decl["V2"].items()): out.append((H(r), frozenset({"範囲", "層"}), f"  - {{is: bridged{s.arity(r)}_{L}, from: {r}}}"))
    elif v == "V3":
        for r in sorted(s.decl["V3"]):
            nm, l = readback(r, s.arity(r))
            for t in law_lines(nm, l): out.append((H(r), frozenset({"範囲"}), t))
            for sen in s.sentences(r):
                f = s.sent_file.get(sen, H(r)); i = "sk(" + ",".join([r] + [str(x) for x in sen[1]]) + ")"
                out.append((f, frozenset({"文の追加"}), f"  - {{is: bf0_verb, from: {i}, to: {r}}}"))
                for p, x in zip(POS, sen[1]): out.append((f, frozenset({"文の追加"}), f"  - {{is: bf0_{p}, from: {i}, to: {x}}}"))
    elif v == "V4":
        for r in sorted(s.decl["V4"]): out.append((H(r), frozenset({"範囲"}), f"  - {{is: bridged{s.arity(r)}, from: {r}}}"))
    return out

def infra(v, s):
    """案を採ったときに 1 度だけ書く共通部（法則の行）。"""
    if v == "V1":
        ars = sorted({s.arity(r) for r in s.decl["V1"]})
        return [t for nm, l in bridging_rules(0, ars) for t in law_lines(nm, l)]
    if v == "V2":
        ls = []
        for L in sorted(set(s.decl["V2"].values())):
            for nm, l in bridging_rules(L, sorted({s.arity(r) for r, x in s.decl["V2"].items() if x == L})): ls += law_lines(nm, l)
        return ls
    return []

def check(v, s):
    w = s.w
    F0, nr0, ne0, bad0, sec0 = w.run()
    orig = {r: set(F0.by.get(r, ())) for r in s.rels}
    claim = bridging_rules(0, {2})[-1]
    if v == "V0": rows = (F0, nr0, ne0, bad0, sec0); ind = 0; extra = {}
    elif v == "V1":
        r1 = sorted(s.decl["V1"])
        rows = w.run(bridging_rules(0, {s.arity(r) for r in r1}), [(f"bridged{s.arity(r)}_0", (r,)) for r in r1])
        ind = len(rows[0].by.get("bf0_verb", ())); extra = {}
    elif v == "V2":
        ds = s.decl["V2"]; rules = []
        for L in sorted(set(ds.values())): rules += bridging_rules(L, {s.arity(r) for r, x in ds.items() if x == L})
        rows = w.run(rules, [(f"bridged{s.arity(r)}_{L}", (r,)) for r, L in ds.items()])
        ind = sum(len(rows[0].by.get(f"bf{L}_verb", ())) for L in set(ds.values())); extra = {}
    elif v in ("V3", "V4"):
        r = sorted(s.decl[v]); pre = individuals([x for x in w.facts if x[0] in set(r)])
        rows = w.run([readback(x, s.arity(x)) for x in r] + [claim], pre)
        ind = len({p[1][0] for p in pre if p[0] == "bf0_verb"}); extra = {}
    elif v == "V5":
        pre2 = []
        for r in s.rels: pre2 += individuals([(r, a) for a in F0.by.get(r, ())])
        rows = w.run([readback(r, s.arity(r)) for r in s.rels] + [claim], pre2)
        ind = len({p[1][0] for p in pre2 if p[0] == "bf0_verb"})
        rows = (rows[0], rows[1], rows[2], rows[3], rows[4] + sec0); extra = {"stage1_sec": round(sec0, 2)}
    F, nr, ne, bad, sec = rows
    same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
    kinds = sorted({str(b[0])[:40] for b in bad})[:3]
    return {"variant": v, "rules": nr, "errors": ne, "violations": len(bad), "kinds": kinds, "same": same, "individuals": ind,
            "sec": round(sec, 2), "ratio": round(sec / sec0, 2), "base_sec": round(sec0, 2), **extra}

def add_rule(w, name, assume, derive):
    w.rules.append((name, {"kind": "law_rule", "assume": assume, "derive": derive, "require": []}))

def downstream(deps, r):
    seen = set(); st = [r]
    while st:
        x = st.pop()
        for y, ds in deps.items():
            if x in ds and y not in seen: seen.add(y); st.append(y)
    return seen

def reach(deps, r):
    seen = set(); st = [r]
    while st:
        x = st.pop()
        for y in deps.get(x, ()):
            if y not in seen: seen.add(y); st.append(y)
    return seen

def pick_s4(s):
    deps = s.w.deps(); cands = []
    for nm, l in s.w.rules:
        for h in l["derive"]:
            n, R, args = T.atom(h)
            if R in s.heads and R not in DECL and s.lv[R] == 0 and len(args) == 2 and args[0] != args[1] and all(a in V for a in args) and not n:
                if not any(set(args) <= set(T.atom(p)[2]) for p in l["assume"] if not T.atom(p)[0]): continue
                qs = [q for q in s.rels if s.arity(q) == 2 and s.lv[q] >= 1 and q != R and R not in reach(deps, q)]
                if qs: cands.append((len(downstream(deps, R)), R, nm, args, sorted(qs, key=lambda q: (s.lv[q], q))[0]))
    cands.sort(); seen = set(); uniq = []
    for c in cands:
        if c[1] not in seen: seen.add(c[1]); uniq.append(c)
    return uniq[0], uniq[-1]

results = []
def record(sc, label, v, res, hb, ha, base_added, note=""):
    d = f"{OUT}/diff/{sc}_{v[:2]}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/a"); os.makedirs(d + "/b")
    for tag, lines in (("a", hb), ("b", ha)):
        byf = collections.defaultdict(list)
        for f, rs, t in lines: byf[f].append(t)
        for f, ts in byf.items():
            p = f"{d}/{tag}/{f}"; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w").write("\n".join(sorted(ts)) + "\n")
    out = subprocess.run(["git", "diff", "--no-index", "--numstat", "a", "b"], cwd=d, capture_output=True, text=True).stdout
    files = {}
    for ln in out.splitlines():
        a_, r_, f_ = ln.split("\t"); files[re.sub(r"^[ab]/", "", f_)] = (int(a_), int(r_))
    cb = collections.Counter((f, t) for f, rs, t in hb); ca = collections.Counter((f, t) for f, rs, t in ha)
    added = sum((ca - cb).values()); removed = sum((cb - ca).values())
    rsn = collections.defaultdict(set)
    for f, rs, t in ha + hb:
        if (ca - cb)[(f, t)] or (cb - ca)[(f, t)]: rsn[f] |= set(rs)
    for f, rs, t in base_added: rsn[f] |= set(rs)
    results.append({"scenario": sc, "label": label, "variant": v, "added": added, "removed": removed, "files": {f: list(x) for f, x in files.items()},
                    "reasons": {f: sorted(r) for f, r in rsn.items()}, "check": res, "note": note, "baseline_added": len(base_added)})
    print(sc, v, f"+{added} -{removed} ファイル {len(files)}", {k: res[k] for k in ("violations", "same", "individuals", "ratio")} if res else "", note, flush=True)

def run_all(sc, label, s_before, s_after, base_added, notes=None):
    notes = notes or {}
    for v in VARS:
        k = v[:2]
        if k == "V0": record(sc, label, v, check("V0", s_after), [], [], base_added); continue
        record(sc, label, v, check(k, s_after), hand(k, s_before), hand(k, s_after), base_added, notes.get(k, ""))

def cd(d): return {k: (set(x) if isinstance(x, set) else dict(x)) for k, x in d.items()}

s0 = St(W0, {}); s0.decl = initial_decl(s0)
print("S0:", len(s0.rels), "関係、基の関係", len(s0.base), "層", dict(collections.Counter(s0.lv[r] for r in s0.rels)), flush=True)
infra_lines = {v: infra(v, s0) for v in ("V1", "V2")}
init = {}
for v in VARS[1:]:
    h = hand(v[:2], s0); init[v] = {"lines": len(h), "files": len({f for f, _, _ in h}), "infra_lines": len(infra_lines.get(v[:2], []))}
    print("初期:", v, init[v], flush=True)
run_all("S0", "現行ライブラリ（変更なし）", s0, s0, [])

# S1 基礎の関係を足す
w1 = s0.w.copy(); add_rule(w1, "new_by_parent", [A("r_parent", "var1", "var2")], [A("r_new", "var1", "var2")])
SY = "cscl/library/syntax/syntax.yaml"
b1 = [(SY, frozenset({"関係追加"}), "  r_new: {is: law_relation}")] + [(SY, frozenset({"関係追加"}), t) for t in law_lines("new_by_parent", w1.rules[-1][1])]
s1 = St(w1, cd(s0.decl)); print("S1: r_new の層", s1.lv["r_new"], flush=True)
run_all("S1", "関係 r_new（r_parent から導く）を足す", s0, s1, b1)

# S2 橋渡しの対象に足す
s2d = cd(s1.decl); notes2 = {}
if s1.lv["r_new"] == 0: s2d["V1"].add("r_new")
else: notes2["V1"] = f"r_new の層 {s1.lv['r_new']} ≠ 写し先の層 0、範囲に入れると循環"
s2d["V2"]["r_new"] = s1.lv["r_new"]
nder = len(s1.w.run()[0].by.get("r_new", ()))
notes2["V3"] = notes2["V4"] = f"導かれる関係: 手で書ける文 0、導かれる文 {nder}"
s2 = St(w1, s2d)
run_all("S2", "r_new を橋渡しの対象に足す", s1, s2, [], notes2)

# S3 領域を足す
PAIRS = [("demo_a", "demo_b"), ("demo_b", "demo_c"), ("demo_c", "demo_d"), ("demo_a", "demo_c"), ("demo_b", "demo_d"), ("demo_a", "demo_d")]
cand = sorted((r for r in s0.base if s0.arity(r) == 2 and s0.lv[r] == 0), key=lambda r: (sum(1 for _, l in s0.w.rules for k in ("assume", "derive") for f in l[k] if T.atom(f)[1] == r), r))
X = None
for r in cand:   # 文を足しても違反が増えない基の関係を選ぶ（変更シナリオ自体を有効にするため）
    wt = s0.w.copy(); wt.facts += [(r, p) for p in PAIRS]
    if len(wt.run()[3]) == 0: X = r; break
print("S3 の関係の候補", len(cand), "選んだ", X, flush=True)
w3 = s0.w.copy(); newf = "cscl/library/demo/demo.yaml"; sf = {}
b3 = [(newf, frozenset({"領域追加"}), t) for t in ("domain: demo", "individuals:", "  demo_a: {}", "  demo_b: {}", "  demo_c: {}", "  demo_d: {}", "facts:")]
for a, b in PAIRS:
    w3.facts.append((X, (a, b))); sf[(X, (a, b))] = newf; b3.append((newf, frozenset({"領域追加"}), f"  - {{is: {X}, from: {a}, to: {b}}}"))
s3 = St(w3, cd(s0.decl), sent_file=sf); print("S3: 文の関係", X, flush=True)
run_all("S3", f"領域 demo を足し、{X} の文 6 件を置く", s0, s3, b3)

# S4 否定の前提を足して層を上げる
for tag, pick in zip(("S4a", "S4b"), pick_s4(s0)):
    nd, R, nm, args, q = pick
    w4 = s0.w.copy()
    for i, (n2, l) in enumerate(w4.rules):
        if n2 == nm and any(T.atom(h)[1] == R for h in l["derive"]):
            l2 = copy.deepcopy(l); l2["assume"].append(A(q, args[0], args[1], neg=True)); w4.rules[i] = (n2, l2); break
    b4 = [(lhome.get(nm, SY), frozenset({"層"}), f"  - {{is: v_assume, from: {nm}, to: {A(q, args[0], args[1], neg=True)}}}")]
    s4 = St(w4, cd(s0.decl)); moved = sorted(r for r in s4.rels if s4.lv[r] > s0.lv[r])
    print(tag, "R =", R, "下流", nd, "q =", q, "層が上がる関係", len(moved), flush=True)
    stale = {k: check(k, s4) for k in ("V1", "V2", "V3", "V4", "V5")}
    for k in stale: print("  宣言を直さない", k, {x: stale[k][x] for x in ("violations", "same", "kinds")}, flush=True)
    d4 = cd(s0.decl); d4["V1"] = {r for r in d4["V1"] if s4.lv[r] == 0}; d4["V2"] = {r: s4.lv[r] for r in d4["V2"]}
    s4f = St(w4, d4)
    run_all(tag, f"{R}（下流 {nd}）の導出に、否定の前提 {q} を足す", s0, s4f, b4, {"V1": f"範囲から外した関係 {len(s0.decl['V1']) - len(d4['V1'])}", "V2": f"層が変わった関係 {len(moved)}"})
    results.append({"scenario": tag, "label": "宣言を直さない場合の検査", "stale": stale, "R": R, "q": q, "downstream": nd, "moved": moved, "moved_n": len(moved)})

# S5 位置 mid を足す（第 3 の位置を持つ関係 r_tri）
w5 = s0.w.copy()
b5 = [(SY, frozenset({"位置追加"}), "  mid: {display: 中間の位置, extends: position}"), (SY, frozenset({"位置追加"}), "  r_tri: {is: law_relation}")]
for i in range(4):
    w5.facts.append(("r_tri", (f"tri_a{i}", f"tri_b{i}", f"tri_c{i}"))); b5.append((SY, frozenset({"位置追加"}), f"  - {{is: r_tri, from: tri_a{i}, to: tri_b{i}, mid: tri_c{i}}}"))
add_rule(w5, "tri_to_xz", [A("r_tri", "var1", "var2", "var3")], [A("r_tri_xz", "var1", "var3")])
b5 += [(SY, frozenset({"位置追加"}), t) for t in law_lines("tri_to_xz", w5.rules[-1][1])] + [(SY, frozenset({"位置追加"}), "  r_tri_xz: {is: law_relation}")]
n_hard = sum(1 for ln in orig_src.splitlines() if re.search(r'\("from", "to"[,)]', ln))
b5.append(("cscl/bootstrap/type_checker/type_checker.py", frozenset({"位置追加"}), "（atom の 1 行。位置名を列挙する箇所は他にもある）"))
s5pre = St(w5, cd(s0.decl))
d5 = cd(s0.decl); d5["V1"].add("r_tri"); d5["V2"]["r_tri"] = s5pre.lv["r_tri"]; d5["V3"].add("r_tri"); d5["V4"].add("r_tri")
s5 = St(w5, d5); print("S5: r_tri の層", s5.lv["r_tri"], "項の数", s5.arity("r_tri"), flush=True)
run_all("S5", "位置 mid を足し、3 項の基の関係 r_tri を置く", s0, s5, b5)

json.dump({"init": init, "infra": {k: len(v) for k, v in infra_lines.items()}, "hard_position_sites": n_hard,
           "checker_patch_lines": sum(1 for l in __import__("difflib").unified_diff(orig_src.splitlines(), patched_src.splitlines(), lineterm="", n=0) if l[:1] in "+-" and l[:3] not in ("+++", "---")),
           "rows": results}, open(OUT + "/scenarios.json", "w"), ensure_ascii=False, indent=1)
