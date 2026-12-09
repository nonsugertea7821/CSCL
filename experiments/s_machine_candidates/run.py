"""案A・B・C を、プログラム × 入力で実行し、基準の機械と比べる。使い方: python run.py"""
import os, sys
import json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim import enabled, apply, State
import machines as M

PROGS = {
    "move": [("dec", "a", 1, 3), ("inc", "b", 0), ("halt",), ("halt",)],   # a を b に移す（0: a>0 なら a-1 して 1 へ）
    "add3": [("inc", "a", 1), ("inc", "a", 2), ("inc", "a", 3), ("halt",)],
    "drain": [("dec", "a", 0, 1), ("halt",)],
    "loop": [("inc", "a", 1), ("dec", "a", 0, 0)],                      # 止まらない
}
# move の命令 1 は inc b して 0 へ戻る。命令 0 の nz は 1、z は 3。
PROGS["move"] = [("dec", "a", 1, 3), ("inc", "b", 0), ("halt",), ("halt",)]
INPUTS = [(0, 0), (1, 0), (3, 2), (5, 0)]
LIMIT = 400
NB = 12   # 案B の上限 N


def run(enc, prog, a, b):
    dist = enc != "A~"
    if enc == "A+":
        prog = M.with_jmp(prog)
        verbs, st, rd = M.verbs_A_jmp(), M.init_A(prog, a, b), M.read_A
    elif enc in ("A", "A~"): verbs, st, rd = M.verbs_A(), M.init_A(prog, a, b), M.read_A
    elif enc == "B": verbs, st, rd = M.verbs_B(), M.init_B(prog, a, b, NB), M.read_B
    else: verbs, st, rd = M.verbs_C(), M.init_C(prog, a, b), None
    steps = maxen = defaults = 0
    halted = False
    created0 = len(st.inds)
    while steps < LIMIT:
        en = enabled(verbs, st, dist)
        if not en:
            halted = ("halted", ("Z", "Z")) in st.facts
            break
        maxen = max(maxen, len(en))
        v, b_ = en[0]
        defaults += apply(v, b_, st)
        steps += 1
    ctr = rd(st) if rd and halted else None
    if enc == "C" and halted:
        ctr = M.read_A(st)
    return dict(halted=halted, counters=ctr, steps=steps, max_enabled=maxen, default_used_steps=defaults,
                individuals_created=len(st.inds) - created0, stuck=(not halted and steps < LIMIT))


rows = []
for pname, prog in PROGS.items():
    for a, b in INPUTS:
        ref_h, ra, rb, rsteps = M.reference(prog, a, b, LIMIT)
        for enc in ["A", "B", "C", "A~", "A+"]:
            r = run(enc, prog, a, b)
            match = (r["halted"] == ref_h) and (not ref_h or r["counters"] == [ra, rb])
            rows.append(dict(prog=pname, a=a, b=b, enc=enc, ref_halted=ref_h, ref=[ra, rb], ref_steps=rsteps,
                             match=match, **r))
json.dump(rows, open("results/rows_full.json", "w"), ensure_ascii=False, indent=1)
print(f"{'prog':6}{'in':>8} {'enc':3} {'halt':>5} {'ref':>9} {'got':>9} {'steps':>6} {'ref_st':>6} {'maxEn':>5} {'dflt':>4} {'new':>4} {'ok':>3}")
for r in rows:
    print(f"{r['prog']:6}{str((r['a'], r['b'])):>8} {r['enc']:3} {str(r['halted']):>5} {str(r['ref']):>9} {str(r['counters']):>9} {r['steps']:>6} {r['ref_steps']:>6} {r['max_enabled']:>5} {r['default_used_steps']:>4} {r['individuals_created']:>4} {'ok' if r['match'] else 'NG':>3}")
