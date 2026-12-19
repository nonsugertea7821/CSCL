#!/usr/bin/env python3
"""規範（規模に 2 乗して理解に必要な範囲を増やさない）の、法則で書ける部分を CSCL で定義する（norm 層）。
使い方: python3 experiments/norm_def/build_norm.py [扇出の上限 b]   （リポジトリの根から。既定 b = 7）

定義（記号。名前は辞書が付ける）:
  ρ(x, y): x の定義が y を参照する（体系の書き方の文 refer）。
  ρ*(x, y): ρ の推移的閉包。x を理解するために読む範囲 R(x) = {y : ρ*(x, y)} の要素。
  扇出の上限 b: 1 つの x が参照する相異なる y の数 ≤ b（x の定義だけで決まる局所の制約）。
  b+1 個の相異なる y を参照する x があれば、違反。
"""
import sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
B = int(sys.argv[1]) if len(sys.argv) > 1 else 7
A, V, R = "v_assume", "v_derive", "v_require"
at = lambda is_, f, t=None, neg=False: {"is": is_, "from": f, **({"to": t} if t is not None else {}), **({"neg": True} if neg else {})}

ind = {"norm": {"is": "domain", "display": "規範の定義"}}
for k, d in [("n_r_reach", "参照の閉包に入る"), ("n_r_never", "起こってはならない")]:
    ind[k] = {"is": "law_relation", "display": d}
for k, d in [("n_reach_direct", "参照する先は、閉包に入る"), ("n_reach_step", "参照する先の閉包は、参照する側の閉包に入る"), ("n_fanout", f"1 つの定義が参照する相異なる先は {B} 以下")]:
    ind[k] = {"is": "law_rule", "display": d}
extra = max(0, B + 2 - 5)   # 変数 var1〜var(B+2)。既定の var1〜var5 のほかに宣言する
for i in range(6, B + 3):
    ind[f"var{i}"] = {"is": "variable", "display": f"変数{i}"}
f = [{"is": "v_use", "from": "norm", "to": "syntax"}, {"is": "v_presume", "from": "norm", "to": "closed_world"}]
add = lambda law, kind, a: f.append({"is": kind, "from": law, "to": a})
add("n_reach_direct", A, at("refer", "var1", "var2")); add("n_reach_direct", V, at("n_r_reach", "var1", "var2"))
add("n_reach_step", A, at("refer", "var1", "var2")); add("n_reach_step", A, at("n_r_reach", "var2", "var3")); add("n_reach_step", V, at("n_r_reach", "var1", "var3"))
ys = [f"var{i}" for i in range(2, B + 3)]   # B+1 個
for i, y in enumerate(ys):
    add("n_fanout", A, at("refer", "var1", y))
    for z in ys[:i]:
        add("n_fanout", A, at("same", z, y, neg=True))
add("n_fanout", R, at("n_r_never", "var1"))
yaml.safe_dump({"domain": "norm", "individuals": ind, "facts": f}, open(ROOT / "cscl/library/norm/norm.yaml", "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
c = yaml.safe_load(open(ROOT / "cscl.yaml"))
if "cscl/library/norm/*.yaml" not in c["library"]: c["library"].append("cscl/library/norm/*.yaml")
yaml.safe_dump(c, open(ROOT / "cscl.yaml", "w"), allow_unicode=True, sort_keys=False)
print("b =", B, "変数", B + 2, "個、法則の原子", sum(1 for x in f if x["from"] == "n_fanout"))
