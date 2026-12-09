"""実験N: 型検査器の結果（n_<段>.json）と、実験Mの clingo の結果（a_<段>.json）を、段ごとに並べる。
使い方: python compare.py <作業ディレクトリ> <出力する md>"""
import json, sys
from pathlib import Path
D = Path(sys.argv[1]); md = ["# 実験N 比較表（自動生成）\n"]
for st in ("base", "d0", "d1"):
    n, a = json.load(open(D / f"n_{st}.json")), json.load(open(D / f"a_{st}.json"))
    md += [f"## 段 {st}",
           f"- 型検査器: 規則 {n['rules']}、関係 {n['relations']}、層 {n['n_strata']}、層別できない関係 {n['strata_bad']}、評価 {n.get('eval_s')} 秒、導いた文 {n.get('facts_out')}、求める文の違反 {n.get('violations')}、probe {n['probes']}。",
           f"- clingo（実験M）: 規則 {a['rules']}、評価 約 {a['ground_s'] + a['solve_s']} 秒、probe {a['probes']}。", "",
           "| 段 j | 型検査器: 規則が同じ類とした組 | clingo: 同 | 組の数が一致 | 型検査器: 参照との不一致 | 参照が同じ類とした組 |", "|---|---|---|---|---|---|"]
    for j in range(7):
        nj = n["by_level"][str(j)]; aj = a["by_level"].get(str(j), {"rule_equal_on_probes": 0})
        md.append(f"| {j} | {nj['rule_equal_on_probes']} | {aj['rule_equal_on_probes']} | {'はい' if nj['rule_equal_on_probes'] == aj['rule_equal_on_probes'] else 'いいえ'} | {nj['disagree']} | {nj['ref_equal_on_probes']} |")
    md.append("")
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md)); print("\n".join(md))
