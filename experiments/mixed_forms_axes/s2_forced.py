"""S2 の補足: 案 1（共有）で、層 1 の r_new を、写し先の層 0 の範囲に入れたときの検査（scenarios.py の S2 は、範囲に入れない状態を検査した）。
使い方: python3 s2_forced.py <ライブラリのルート> <出力ディレクトリ>"""
import sys, os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "scenarios.py"), encoding="utf-8").read()
sys.argv = [sys.argv[0]] + sys.argv[1:3]
exec(compile(src[:src.index("results = []")], "scenarios_head", "exec"))
def cd(d): return {k: (set(x) if isinstance(x, set) else dict(x)) for k, x in d.items()}
s0 = St(W0, {}); s0.decl = initial_decl(s0)
w1 = s0.w.copy(); add_rule(w1, "new_by_parent", [A("r_parent", "var1", "var2")], [A("r_new", "var1", "var2")])
d = cd(s0.decl); d["V1"].add("r_new"); s = St(w1, d)
r = check("V1", s)
print("S2 強制（案 1 共有に r_new を入れる）:", r["violations"], r["kinds"], "一致", r["same"], "r_new の層", s.lv["r_new"])
