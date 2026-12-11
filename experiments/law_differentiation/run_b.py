"""手順 B（検査器の最小の変更: 2か所）。使い方: python3 -I experiments/law_differentiation/run_b.py → results/summary_b.json、results/checker.patch。判定はしない。"""
import difflib, json, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib
from lib import *

OLD1 = """            if set(G.get(sect) or []) != ws:
"""
NEW1 = """            if not (ws <= set(G.get(sect) or []) if sect == "laws" else set(G.get(sect) or []) == ws):   # 変更 (1): laws は、型検査が名前で読む語を含めば足りる
"""
OLD2 = """    O["laws"] = {i: {"kind": short(x["is"]), "display":"""
NEW2 = """    def _root(k, hops=0):   # 変更 (2): extends をたどって law_rule・law_given に着く概念まで、法則の種類として許す
        n = O["nodes"].get(k) or {}
        s = short(k)
        if s in ("law_rule", "law_given") or hops > 20 or not n.get("extends"):
            return s
        return _root(n["extends"], hops + 1)
    O["laws"] = {i: {"kind": _root(x["is"]), "display":"""
OLD3 = """    kinds = set((O.get("grammar") or {}).get("laws") or [])"""
assert OLD3  # 法則の種類の集合は、文法の laws（足した概念を含む）から取る。変更なし

def patch_checker(t):
    for o, n in [(OLD1, NEW1), (OLD2, NEW2)]:
        assert t.count(o) == 1, o
        t = t.replace(o, n)
    return t

def jobs():
    J = [("B0_base/W0", None, None, "W0")]              # 検査器だけ変えて、概念も法則も足さない。基準
    J.append(("B_nodes/W0", lib.syntax_with_nodes(), None, "W0"))
    ind, f = dax_unique_law()
    for w in WORLDS: J.append((f"B_law/{w}", lib.syntax_with_nodes(), law_file([], ind, f), w))
    # 別の書き方: 法則の種類が constraint_law（一意性の下位でない）の場合
    ind2, f2 = dax_unique_law("constraint_law")
    J.append(("B_constraint/W1", lib.syntax_with_nodes(), law_file([], ind2, f2), "W1"))
    # 限界に書いた確認: 概念の名前と、規則の中身が食い違う法則を、検査器が止めるか（名前だけの分類か）
    pre = [KIND("var1", "var3", "var5"), KIND("var2", "var3", "var6")]
    cases = {
        "mis_unique_requires_other": ("unique_law", rule("dax_bad", pre, ["{is: v_refer, from: var1, to: var2}"])),      # 一意性制約と名乗るが、求める文は same でない
        "mis_unique_derives": ("unique_law", rule("dax_bad", pre, [], ["{is: v_refer, from: var1, to: var2}"])),        # 一意性制約と名乗るが、導く規則
        "mis_derivation_requires": ("derivation_law", rule("dax_bad", pre, [SAME])),                                      # 導出の法則と名乗るが、求める規則
        "mis_constraint_derives": ("constraint_law", rule("dax_bad", pre, [], ["{is: v_refer, from: var1, to: var2}"])), # 制約の法則と名乗るが、導く規則
    }
    for nm, (kind, fs) in cases.items():
        J.append((f"B_{nm}/W0", lib.syntax_with_nodes(), law_file([], [f"  dax_bad: {{is: {kind}, display: 名前と中身が食い違う法則}}"], fs), "W0"))
    return J

def go(j):
    key, sedit, lawtext, w = j
    d = lib.make_copy(key.replace("/", "_"), syntax_edit=sedit, checker_edit=patch_checker)
    r = lib.run_in(d, w, lawtext); r["variant"] = key
    print(key, r["n_errors"], r["by_law"] if r["n_errors"] >= 0 else r["crashed"], flush=True)
    return key, r

if __name__ == "__main__":
    (lib.HERE / "results").mkdir(exist_ok=True)
    p = ROOT / "cscl/bootstrap/type_checker/type_checker.py"
    a = p.read_text(encoding="utf-8"); b = patch_checker(a)
    (lib.HERE / "results" / "checker.patch").write_text("".join(difflib.unified_diff(a.splitlines(True), b.splitlines(True), "type_checker.py", "type_checker.py(patched)")), encoding="utf-8")
    with ThreadPoolExecutor(4) as ex: res = dict(ex.map(go, jobs()))
    (lib.HERE / "results" / "summary_b.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
