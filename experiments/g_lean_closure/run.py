"""実験G 手順3: G1（規則の依存）を数え、Lean の結果（G2〜G4）と合わせて results/results.md を作る。
使い方: python run.py <作業ディレクトリ（world.json と result.json がある）> <出力ディレクトリ>"""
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
world, res = json.load(open(W / "world.json")), json.load(open(W / "result.json"))
elems = world["elems"]

# ---- G1
heads = {}
for lid, l in rules:
    for f in l["derive"]:
        heads.setdefault(tc.atom(f)[1], []).append(lid)
edge = collections.defaultdict(set)   # 導く関係 → 前提の関係
for lid, l in rules:
    for h in {tc.atom(f)[1] for f in l["derive"]}:
        for p in l["assume"]:
            edge[h].add(tc.atom(p)[1])


def reach(a):
    seen, st = set(), [a]
    while st:
        x = st.pop()
        for y in edge.get(x, ()):
            if y not in seen:
                seen.add(y)
                st.append(y)
    return seen


rec_rel = {h for h in heads if h in reach(h)}
st, _ = tc.strata(rules)
g1 = collections.Counter()
rows1 = []
for lid, l in rules:
    if not l["derive"]:
        continue
    hs = {tc.atom(f)[1] for f in l["derive"]}
    kind = "基礎の関係を導く" if hs & BASE else "r_* を導く"
    rec = bool(hs & rec_rel)
    neg = any(tc.atom(p)[0] or tc.counted(p) for p in l["assume"])
    g1[(kind, "再帰" if rec else "再帰なし", "否定・個数あり" if neg else "否定・個数なし")] += 1
    rows1.append((lid, kind, rec, neg, max(st[h] for h in hs)))
levels = collections.Counter(r[4] for r in rows1)

md = ["# 実験G 結果（自動生成。基準は README）\n",
      f"種 {res['seed']} 文、Python が閉じた世界 {res['pyTotal']} 文、Lean が閉じた世界 {res['leanTotal']} 文。"
      f"Lean の実行時間: 閉じる {res['ms']['closure']} ms、G3 の検査 {res['ms']['check']} ms、G4（規則159件を1件ずつ抜いて閉じなおす）{res['ms']['g4']} ms。\n",
      "## G1 規則の依存（v_derive 159件）",
      "導く関係が基礎の関係か r_* か、再帰するか（導く関係が、前提の関係から辺をたどって自分に戻る）、前提に否定か個数の限定があるか。\n",
      "| 導く先 | 再帰 | 前提 | 件数 |", "|---|---|---|---|"]
md += [f"| {k[0]} | {k[1]} | {k[2]} | {v} |" for k, v in sorted(g1.items())]
md += ["", f"再帰する関係: {len(rec_rel)} 個（{', '.join(sorted(rec_rel))}）", "",
       "層ごとの規則の数: " + ", ".join(f"層{k}: {v}" for k, v in sorted(levels.items())),
       f"導く関係の層が割れて型検査器が飛ばす規則: {sum(1 for r in world['rules'] if r['level'] == -1)} 件", ""]

md += ["## G2 閉じた世界の再現", f"Python にだけある文: {len(res['onlyPy'])}（20件まで表示）、Lean にだけある文: {len(res['onlyLean'])}（20件まで表示）。",
       "関係ごとの食い違い（0 でない行だけ）:"]
diff = [r for r in res["g2"] if r["onlyLean"] or r["onlyPy"]]
md += ["", "| 関係 | Lean の文数 | Python の文数 | Lean にだけ | Python にだけ |", "|---|---|---|---|---|"]
md += [f"| {r['rel']} | {r['lean']} | {r['py']} | {r['onlyLean']} | {r['onlyPy']} |" for r in diff] or ["| （なし） | | | | |"]
md += ["", f"比べた関係は {len(res['g2'])} 個、合計 {res['leanTotal']} 文。", ""]

md += ["## G3 求める文の検査（v_require 54件）", f"Lean が見つけた、破られた束縛: {len(res['g3'])} 件。"]
for v in res["g3"][:20]:
    md.append(f"- {v['law']}: {[elems[x] if x is not None else None for x in v['b']]}")
md += [""]

g4 = res["g4"]
changed = [r for r in g4 if r["lost"] or r["gained"]]
md += ["## G4 規則を1件抜く", f"規則 {len(g4)} 件を1件ずつ抜いて閉じなおした。閉じた世界の文が変わった規則: {len(changed)} 件、変わらなかった規則: {len(g4) - len(changed)} 件。",
       "ここで「減る」は、全部の規則で閉じた世界にあって、抜いたあとの世界に無い文。「増える」は逆（否定の前提のために起こりうる）。\n",
       "### 文が変わった規則", "| 規則 | 減る文 | 増える文 | 減る関係（文数） |", "|---|---|---|---|"]
for r in sorted(changed, key=lambda r: -r["lost"]):
    lb = ", ".join(f"{k}:{v}" for k, v in r["lostByRel"].items())
    md.append(f"| {r['id']} | {r['lost']} | {r['gained']} | {lb} |")
md += ["", "### 文が変わらなかった規則", ", ".join(sorted(r["id"] for r in g4 if not r["lost"] and not r["gained"])), ""]
(OUT / "results.md").write_text("\n".join(md) + "\n", encoding="utf-8")
print("\n".join(md))
