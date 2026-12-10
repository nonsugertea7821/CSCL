"""事後（事前登録外）: 差分検査が、sim.py の意味論の食い違いを検出できるかを確かめる。sim.py を壊した版で run.py を実行し、食い違いの数を見る。"""
import json, sys, contextlib, io
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import sim
orig_holds, orig_enabled, orig_apply = sim.State.holds, sim.enabled, sim.apply
def m_unst(self, reading, rel, args):          # M1: 述べられていない（neg）の読みを逆にする
    if reading == sim.UNST: return (rel, args) in self.facts
    return orig_holds(self, reading, rel, args)
def m_distinct(verbs, st, distinct=True): return orig_enabled(verbs, st, False)   # M2: 束縛が別の個体でなくてもよい
def m_open(self, reading, rel, args):          # M3: 述べていない文を真とみなす（閉世界でなく）
    key = (rel, args)
    if reading == sim.UNST: return key not in self.facts
    return self.facts.get(key, True) == reading
def m_noretract(v, b, st):                     # M4: neg の post が述べたことを取り消さない
    for r, rel, args in v.post:
        key = (rel, tuple(b[a] for a in args))
        if r == sim.UNST: continue
        st.facts[key] = r
    return False
muts = {"M1_unst_inverted": ("State.holds", m_unst), "M2_not_distinct": ("enabled", m_distinct),
        "M3_open_true": ("State.holds", m_open), "M4_no_retract": ("apply", m_noretract)}
res = {}
for name, (what, fn) in muts.items():
    sim.State.holds, sim.enabled, sim.apply = orig_holds, orig_enabled, orig_apply
    if what == "State.holds": sim.State.holds = fn
    elif what == "enabled": sim.enabled = fn
    else: sim.apply = fn
    sys.argv = ["run.py", "2000"]
    g = {"__file__": str(HERE / "run.py"), "__name__": "__main__"}
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        exec(compile(open(HERE / "run.py").read(), "run.py", "exec"), g)
    s = g["stats"]
    res[name] = {k: s[k] for k in ("worlds", "c1_diff", "c2_diff", "c3_diff", "c4_diff")}
    print(name, res[name])
# run.py が書いた summary.json を、元の結果で上書きされないよう退避しているので、ここで復元する
json.dump(res, open(HERE / "results" / "mutation.json", "w"), ensure_ascii=False, indent=1)
