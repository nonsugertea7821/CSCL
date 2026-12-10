"""事後の測定（事前登録にない）。AL1 の「軸がない世界」は、担い手を上位の軸 amount に付け替えたため、証人の組は
『単位の軸である（兄弟の軸がある）』ことだけで生じる。同質性（同じ種類の既存の軸があるか）を問うには、
軸 A の担い手を、同じ種類の既存の軸 B に付け替えた世界（A を B に併合した世界）との比較が要る。
使い方: python3 -I post_hoc_merge.py [CMT のルート]（run.py の関数を読み込む）"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); ARGV = sys.argv[:]
sys.argv = ["run.py", "post"] + ARGV[1:]
src = open(os.path.join(HERE, "run.py"), encoding="utf-8").read().split('if __name__ == "__main__":')[0]
exec(compile(src, "run.py", "exec"))
T, Tc = load(prepare(None)); N0 = dict(Tc.N)
for a in ("dollar", "euro"): Tc.AX[a] = {"display": a, "source": "any", "value": "number", "extends": "amount"}
N0["subj.money_usd"] = dict(N0["subj.money"], axis="dollar"); N0["subj.money_eur"] = dict(N0["subj.money"], axis="euro")   # 合成の複製（実験AD の W2）
Q = sorted(q for q, n in N0.items() if isinstance(n.get("axis"), str)); axis_w = {q: N0[q]["axis"] for q in Q}
det_w, info = detect(T, Tc, N0, Q, axis_w); res = dict(info=info, detected=len(det_w), merges={})
for A, B in (("hours", "days"), ("days", "hours"), ("dollar", "yen"), ("euro", "dollar"), ("euro", "yen"), ("sai", "cm")):
    N2 = {q: (dict(n, axis=B) if n.get("axis") == A else n) for q, n in N0.items()}; axis2 = {q: N2[q].get("axis") for q in Q}
    det2, info2 = detect(T, Tc, N2, Q, axis2); wit = sorted(det_w - det2); rev = sorted(det2 - det_w)
    ent = dict(witness_pairs=len(wit), reverse_pairs=len(rev), examples=[f"{x.split('.')[-1]}→{y.split('.')[-1]}" for x, y in wit[:12]])
    for c in CONV:
        lab = lambda x, y: d3_wrong(None, axis_w[x], axis_w[y], CONV[c])
        ent[c] = dict(d3_wrong=sum(1 for x, y in wit if lab(x, y)), d3_not_wrong=sum(1 for x, y in wit if lab(x, y) is False))
    res["merges"][f"{A}→{B}"] = ent; print(A, B, ent, flush=True)
OUT("post_hoc_merge.json", res)
