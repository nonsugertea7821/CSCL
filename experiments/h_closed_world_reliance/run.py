"""実験H 手順4: H1〜H4 の表を作る。使い方: python run.py <作業ディレクトリ（world.json と result_pos.json）> <出力ディレクトリ>"""
import collections
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
W, OUT = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402

T, O, Dm = tc.build()
rules = tc.law_rules(O)
BASE = set(O["base"])
world = json.load(open(W / "world.json"))
res = json.load(open(W / "result_pos.json"))
pos = json.load(open(W / "world_pos.json"))
elems, rels = world["elems"], world["rels"]
excluded = set(pos["excluded"])
g2 = {r["rel"]: r for r in res["g2"]}

# 種に、偽と述べた文があるか: val の文のうち、truth: false を含むもの
val_id = rels.index("val") if "val" in rels else None
val_false = [elems[f[2]] for f in world["seed"] if f[0] == val_id and "truth" in elems[f[2]] and "false" in elems[f[2]]]

heads = collections.defaultdict(list)
for lid, l in rules:
    for f in l["derive"]:
        heads[tc.atom(f)[1]].append(lid)

# H1
tot = {k: sum(r[k] for r in res["g2"]) for k in ("lean", "py", "onlyLean", "onlyPy")}
md = ["# 実験H 結果（自動生成。基準は README）\n",
      f"種 {res['seed']} 文。M（導出後の世界）{tot['py']} 文。M⁺（P⁺ で導出した世界、P⁺ は導く規則 {159 - len(excluded)} 件）{tot['lean']} 文。",
      f"M⁺ にあって M に無い文: {tot['onlyLean']}。M にあって M⁺ に無い文（閉世界に依存する文）: {tot['onlyPy']}（M の {100 * tot['onlyPy'] / tot['py']:.1f}%）。",
      f"種の `val` の文のうち truth: false を含むもの: {len(val_false)} 文（偽と述べた文の目安。{val_false[:3]}）。\n",
      "## H1 関係ごとの文数（導かれる関係72個 + 導かれない関係。M にも M⁺ にも文がある関係だけ）",
      "| 関係 | M | M⁺ | M にだけ（閉世界に依存） | M⁺ にだけ |", "|---|---|---|---|---|"]
for r in sorted(res["g2"], key=lambda r: -r["onlyPy"]):
    md.append(f"| {r['rel']}{'（導かれる）' if r['rel'] in heads else ''} | {r['py']} | {r['lean']} | {r['onlyPy']} | {r['onlyLean']} |")

# H2
both = [h for h in heads if g2.get(h, {}).get("onlyPy", 0) > 0]
none_ = [h for h in heads if g2.get(h, {}).get("onlyPy", 0) == 0]
md += ["", f"## H2 導かれる関係 {len(heads)} 個の分け方",
       f"- 閉世界に依存する文を持つ関係: {len(both)} 個",
       f"- 閉世界に依存する文を持たない関係: {len(none_)} 個（{', '.join(sorted(none_))}）", ""]

# H3
v = collections.Counter(x["law"] for x in res["g3"])
md += ["## H3 M⁺ での求める法則の違反", f"違反の総数 {len(res['g3'])} 件、違反を持つ法則 {len(v)} 件（求める法則 54 件のうち）。M では0件だった。",
       "| 法則 | 違反の数 | 式 |", "|---|---|---|"]


def at(f):
    neg, rel, args = tc.atom(f)
    return ("¬" if neg else "") + f"{rel}({','.join(map(str, args))})"


for lid, n in v.most_common():
    l = O["laws"][lid]
    md.append(f"| {lid} | {n} | `{' ∧ '.join(at(a) for a in l['assume'])} → {' ∧ '.join(at(a) for a in l['require'])}` |")
md += ["", f"違反を持たない求める法則: {54 - len(v)} 件", ""]

# H4
md += ["## H4 前提に否定・個数を持つ規則（47件）の導く関係", "| 規則 | 導く関係 | その関係の M にだけある文の数 |", "|---|---|---|"]
for lid, l in rules:
    if lid in excluded:
        for h in sorted({tc.atom(f)[1] for f in l["derive"]}):
            md.append(f"| {lid} | {h} | {g2.get(h, {}).get('onlyPy', 0)} |")
(OUT / "results.md").write_text("\n".join(md) + "\n", encoding="utf-8")
print("\n".join(md[:90]))
