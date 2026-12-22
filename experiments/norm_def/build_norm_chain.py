#!/usr/bin/env python3
"""規範を、数える操作を増加する鎖で書いて、CSCL で定義する（norm 層、鎖の版）。
使い方: python3 experiments/norm_def/build_norm_chain.py [扇出の上限 b] [理解の範囲の上限 w]   （リポジトリの根から）

識別子の全順序（検査器が隣り合う組 n_succ を文として出す）から、順序 lt を導く。
相異なる要素の数: 集合 S(x) の要素は全順序に並ぶので、「S(x) の要素が k 個以上ある」⇔「長さ k の増加する鎖がある」。
  C_1(x, z) ⇐ S(x, z)
  C_{k+1}(x, z) ⇐ C_k(x, y) ∧ lt(y, z) ∧ S(x, z)
  |S(x)| ≤ m  ⇔  C_{m+1}(x, ·) が空。空でなければ違反。
S = 参照 refer（扇出の上限 b）、参照の閉包 reach（理解の範囲 R(x) の上限 w）。
"""
import sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
B = int(sys.argv[1]) if len(sys.argv) > 1 else 7
W = int(sys.argv[2]) if len(sys.argv) > 2 else 54
A, V, R = "v_assume", "v_derive", "v_require"
at = lambda is_, f, t=None, neg=False: {"is": is_, "from": f, **({"to": t} if t is not None else {}), **({"neg": True} if neg else {})}
ind = {"norm": {"is": "domain", "display": "規範の定義"}}
f = [{"is": "v_use", "from": "norm", "to": "syntax"}]
rel = lambda k, d: ind.__setitem__(k, {"is": "law_relation", "display": d})
law = lambda k, d: ind.__setitem__(k, {"is": "law_rule", "display": d})
add = lambda l, kind, a: f.append({"is": kind, "from": l, "to": a})
for k, d in [("n_succ", "識別子の順序で隣り合う"), ("n_r_lt", "識別子の順序で前にある"), ("n_r_reach", "参照の閉包に入る"), ("n_r_never", "起こってはならない")]:
    rel(k, d)
law("n_lt_direct", "隣り合う二つは、順序で前後する"); add("n_lt_direct", A, at("n_succ", "var1", "var2")); add("n_lt_direct", V, at("n_r_lt", "var1", "var2"))
law("n_lt_step", "隣の先の順序も、順序に入る"); add("n_lt_step", A, at("n_succ", "var1", "var2")); add("n_lt_step", A, at("n_r_lt", "var2", "var3")); add("n_lt_step", V, at("n_r_lt", "var1", "var3"))
law("n_reach_direct", "参照する先は、閉包に入る"); add("n_reach_direct", A, at("refer", "var1", "var2")); add("n_reach_direct", V, at("n_r_reach", "var1", "var2"))
law("n_reach_step", "参照する先の閉包は、参照する側の閉包に入る"); add("n_reach_step", A, at("refer", "var1", "var2")); add("n_reach_step", A, at("n_r_reach", "var2", "var3")); add("n_reach_step", V, at("n_r_reach", "var1", "var3"))


def chain(tag, base_rel, m, label):
    """base_rel(x, z) の z が m+1 個以上あれば違反。"""
    for k in range(1, m + 2):
        rel(f"n_c_{tag}{k}", f"{label}が {k} 個以上ある鎖の最後")
    law(f"n_{tag}_c1", f"{label}の鎖は、長さ 1 から始まる"); add(f"n_{tag}_c1", A, at(base_rel, "var1", "var2")); add(f"n_{tag}_c1", V, at(f"n_c_{tag}1", "var1", "var2"))
    for k in range(1, m + 1):
        n = f"n_{tag}_c{k+1}"
        law(n, f"{label}の鎖を、長さ {k} から {k+1} へ、順序で後の要素へ延ばす")
        add(n, A, at(f"n_c_{tag}{k}", "var1", "var2")); add(n, A, at("n_r_lt", "var2", "var3")); add(n, A, at(base_rel, "var1", "var3")); add(n, V, at(f"n_c_{tag}{k+1}", "var1", "var3"))
    law(f"n_{tag}_limit", f"{label}は {m} 以下"); add(f"n_{tag}_limit", A, at(f"n_c_{tag}{m+1}", "var1", "var2")); add(f"n_{tag}_limit", V, at("n_r_never", "var1"))


chain("f", "refer", B, "1 つの定義が参照する相異なる先")
chain("r", "n_r_reach", W, "理解の範囲の要素")
# 起こってはならないものが導かれたら違反（求める文は、導かれることのない関係）
rel("n_r_ok", "起こってよい")
law("n_nothing_never", "起こってはならないことは起こらない"); add("n_nothing_never", A, at("n_r_never", "var1")); add("n_nothing_never", R, at("n_r_ok", "var1"))
ind.update({"n_r_ok": ind["n_r_ok"]})
yaml.safe_dump({"domain": "norm", "individuals": ind, "facts": f}, open(ROOT / "cscl/library/norm/norm.yaml", "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
print(f"b = {B}, w = {W}、関係 {sum(1 for v in ind.values() if v['is']=='law_relation')}、法則 {sum(1 for v in ind.values() if v['is']=='law_rule')}、文 {len(f)}")
