"""実験O: 軽くした規則（o_<段>.json）と、実験N（n_<段>.json）を、段ごとに並べる。全候補対の結果（o_full_base.json）があれば、それも載せる。
使い方: python compare_o.py <作業ディレクトリ> <出力する md>"""
import json, os, sys
from pathlib import Path
D = Path(sys.argv[1]); md = ["# 実験O 比較表（自動生成）\n"]
nmem = {"base": 4.70, "d0": 4.73, "d1": 4.81}
for st in ("base", "d0", "d1"):
    n, o = json.load(open(D / f"n_{st}.json")), json.load(open(D / f"o_{st}.json"))
    md += [f"## 段 {st}（probe {o['probes']} 組）", "| | 実験N | 実験O |", "|---|---|---|",
           f"| 規則 / 関係 / 層 | {n['rules']} / {n['relations']} / {n['n_strata']} | {o['rules']} / {o['relations']} / {o['n_strata']} |",
           f"| 導いた文 | {n['facts_out']:,} | {o['facts_out']:,} |",
           f"| 評価時間（秒） | {n['eval_s']} | {o['eval_s']} |",
           f"| ピークのメモリ（MB） | 測っていない | {o.get('peak_rss_mb')} |", "",
           "| 段 j | N: 規則が同じ類とした組 | O: 同 | 一致 | O: 参照との不一致 | 参照が同じ類とした組 |", "|---|---|---|---|---|---|"]
    for j in range(5):
        nj, oj = n["by_level"][str(j)], o["by_level"][str(j)]
        md.append(f"| {j} | {nj['rule_equal_on_probes']} | {oj['rule_equal_on_probes']} | {'はい' if nj['rule_equal_on_probes'] == oj['rule_equal_on_probes'] else 'いいえ'} | {oj['disagree']} | {oj['ref_equal_on_probes']} |")
    md.append("")
p = D / "o_full_base.json"
if p.exists():
    f = json.load(open(p))
    md += ["## 全候補対（base）", f"probe {f['probes']} 組、導いた文 {f.get('facts_out'):,}、評価 {f.get('eval_s')} 秒、ピークのメモリ {f.get('peak_rss_mb')} MB。"]
    for j, v in f.get("by_level", {}).items():
        md.append(f"- 段 {j}: 規則が同じ類とした組 {v['rule_equal_on_probes']}、参照との不一致 {v['disagree']}")
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(md) + "\n"); print("\n".join(md))
