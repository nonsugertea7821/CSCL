"""事後の集計（事前登録にない）。AM1 の at_axis_strict の違反 41 件の内訳（軸ごと、比べる概念が軸を持つか）。
使い方: python3 -I post_hoc.py [CMT のルート]（run.py の関数を読み込む）"""
import sys, os, re, collections, json
HERE = os.path.dirname(os.path.abspath(__file__)); ARGV = sys.argv[:]
src = open(os.path.join(HERE, "run.py"), encoding="utf-8").read().split('if __name__ == "__main__":')[0]
exec(compile(src, "run.py", "exec"))
d = prepare(None); patch_strict(d); T, Tc = load(d); N0 = dict(Tc.N)
errs = [e for e in errors_of(T, Tc, N0) if STRICT["name"] in e]
by = collections.Counter(); has_ax = collections.Counter(); wdom = collections.Counter(); both = collections.Counter()
for e in errs:
    m = re.search(r"var2=([^,\s]+), var3=([^,\s]+)", e); w, a = m.group(1), m.group(2)
    wa = N0.get(w, {}).get("axis") if isinstance(N0.get(w), dict) else None
    by[a] += 1; has_ax["W が軸を持つ" if wa else "W が軸を持たない"] += 1; both[(a, wa or "なし")] += 1
res = dict(total=len(errs), by_at_axis=dict(by), w_has_axis=dict(has_ax), pairs={f"{a}|{b}": n for (a, b), n in both.items()})
OUT("post_hoc.json", res); print(res)
