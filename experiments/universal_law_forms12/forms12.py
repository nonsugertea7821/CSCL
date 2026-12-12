#!/usr/bin/env python3
"""全称法則の書き方 12 通りを型検査器に通す（README.md の手順）。判定はしない。"""
import itertools, json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "universal_law_families"))
import run as F   # #206 の run_copy・asm・drv を使う
F.RES = HERE / "results"; F.TMP = F.RES / "tmp"; F.RES.mkdir(exist_ok=True)
asm, drv = F.asm, F.drv
LAW = "u_x"
REIF_PREM = [asm(LAW, "{is: fact_verb, from: var1, to: var_r}"), asm(LAW, "{is: fact_from, from: var1, to: var2}"), asm(LAW, "{is: fact_to, from: var1, to: var3}")]
INC = asm(LAW, "{is: u_include, from: var_r, to: var_s}")
CORE = {
    ("前提", "変数"): [INC, asm(LAW, "{is: var_r, from: var1, to: var2}"), drv(LAW, "{is: exists, from: var1}")],
    ("前提", "新しい個体"): [INC] + REIF_PREM + [drv(LAW, "{is: fact_verb, from: var4, to: u_include}")],
    ("前提", "同じ個体"): [INC] + REIF_PREM + [drv(LAW, "{is: fact_verb, from: var1, to: u_include}")],
    ("導く文", "変数"): [INC, asm(LAW, "{is: part, from: var1, to: var2}"), drv(LAW, "{is: var_s, from: var1, to: var2}")],
    ("導く文", "新しい個体"): [INC] + REIF_PREM + [drv(LAW, "{is: fact_verb, from: var4, to: var_s}"), drv(LAW, "{is: fact_from, from: var4, to: var2}"), drv(LAW, "{is: fact_to, from: var4, to: var3}")],
    ("導く文", "同じ個体"): [INC] + REIF_PREM + [drv(LAW, "{is: fact_verb, from: var1, to: var_s}")],
}
DECL = {
    "事実": ([], ["  - {is: u_incl, from: v_use, to: v_depend}"]),
    "法則": (["  u_decl: {is: law_rule, display: 宣言}"], [asm("u_decl", "{is: exists, from: var1}"), drv("u_decl", "{is: u_include, from: v_use, to: v_depend}")]),
}
EARLIER = {("前提", "変数", "事実"): "A", ("導く文", "変数", "事実"): "B", ("導く文", "新しい個体", "事実"): "C", ("導く文", "同じ個体", "法則"): "D2", ("導く文", "同じ個体", "事実"): "D3"}


DECL3 = "事実（関係の個体）"
NODE3 = ["  u_incl2: {display: 包含する2, extends: occurrent, from: law_relation, to: law_relation, holds: [{is: refer, from: from, to: to}]}"]
IND3 = ["  u_ra: {is: law_relation, display: 関係a}", "  u_rb: {is: law_relation, display: 関係b}"]


def main():
    out = {}
    for i, ((pos, ind), (dk, (dinds, dfacts))) in enumerate(itertools.product(CORE.keys(), DECL.items())):
        inds = ["  u_x: {is: law_rule, display: 試み}"] + dinds
        r = F.run_copy(f"f12_{i}", inds, CORE[(pos, ind)] + dfacts)
        key = f"{pos}／{ind}／{dk}"
        r["earlier"] = EARLIER.get((pos, ind, dk), "")
        out[key] = r
        print(key, "→ exit", r["exit"], r["earlier"], r["errors"][:2])
    for (pos, ind) in CORE:
        core = [x.replace("u_include", "u_incl2") for x in CORE[(pos, ind)]]
        r = F.run_copy(f"f12_{pos}_{ind}_3", ["  u_x: {is: law_rule, display: 試み}"] + IND3, core + ["  - {is: u_incl2, from: u_ra, to: u_rb}"], NODE3)
        r["earlier"] = ""
        out[f"{pos}／{ind}／{DECL3}"] = r
        print(f"{pos}／{ind}／{DECL3}", "→ exit", r["exit"], r["errors"][:2])
    (HERE / "results" / "forms12.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    acc = [k for k, v in out.items() if v["exit"] == 0]
    print("受け付けた:", len(acc), "/", len(out)); print([k for k in acc])


if __name__ == "__main__":
    main()
