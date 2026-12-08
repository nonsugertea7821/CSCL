"""実験F（README.md の基準）。使い方: python classify.py <出力ディレクトリ>"""
import collections
import glob
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
BASE = {"same", "above", "exists", "refer", "depend", "part", "after", "involve"}
INPUT_CAT = {}
for cat, rels in {
    "字句": "display r_written", "個体の事実": "fact_verb fact_from fact_to is",
    "概念": "extends from to new_kind form sig_class",
    "式": "mod mod_by_name mod_content of with position neg at quant val cmp holds pre part_of_verb part_from part_to assume_neg refer",
    "軸": "axis value", "モジュール": "domain law_domain v_use presume", "存在": "exists",
    "基礎の関係": "same above part after depend involve"}.items():
    for r in rels.split():
        INPUT_CAT[r] = cat

laws, disp, given = collections.OrderedDict(), {}, []
for f in sorted(glob.glob(str(ROOT / "cscl/library/*/*.yaml"))):
    d = yaml.safe_load(open(f, encoding="utf-8"))
    for sec in ("individuals", "nodes"):
        for k, v in (d.get(sec) or {}).items():
            if isinstance(v, dict) and v.get("is") in ("law_rule", "law_given"):
                disp[k] = v.get("display")
                if v["is"] == "law_given":
                    given.append((k, d["domain"]))
    for fa in d.get("facts") or []:
        if isinstance(fa, dict) and fa.get("is") in ("v_assume", "v_require", "v_derive"):
            L = laws.setdefault(fa["from"], {"assume": [], "derive": [], "require": [], "dom": d["domain"]})
            L[fa["is"][2:]].append(fa["to"])

heads = {a["is"] for L in laws.values() for a in L["derive"]}
cat = {r: {c} for r, c in INPUT_CAT.items() if r not in heads}
changed = True
while changed:
    changed = False
    for L in laws.values():
        body = set()
        for a in L["assume"]:
            body |= cat.get(a["is"], set())
        for a in L["derive"]:
            if a["is"] in BASE and a["is"] in INPUT_CAT:
                body |= {INPUT_CAT[a["is"]]}
            old = cat.get(a["is"], set())
            if not body <= old:
                cat[a["is"]] = old | body
                changed = True


def at(a):
    args = ",".join(str(a[s]) for s in ("from", "to") if s in a)
    extra = "".join(f"[{k}={a[k]}]" for k in a if k not in ("is", "from", "to", "neg"))
    return ("¬" if a.get("neg") else "") + f"{a['is']}({args}){extra}"


def formula(L):
    pre = " ∧ ".join(at(a) for a in L["assume"]) or "⊤"
    con = " ∧ ".join(at(a) for a in L["derive"] + L["require"])
    return f"{pre} → {con}"


def shape3(n, L):
    A, C = L["assume"], L["derive"] + L["require"]
    rels = {a["is"] for a in A + C}
    if len(A) == 2 and len(C) == 1 and len(rels) == 1:
        r = C[0]["is"]
        return "部分全体論" if r == "part" else "順序の理論"
    if len(A) == 2 and len(C) == 1 and C[0]["is"] == "same":
        return "部分全体論" if A[0]["is"] == "part" else "順序の理論"
    if len(A) == 1 and len(C) == 1 and C[0].get("neg"):
        return "部分全体論" if A[0]["is"] == "part" else "順序の理論"
    if rels == {"exists", "same"}:
        return "自由論理"
    if "exists" in rels and len(A) == 2:
        return "存在論的依存の理論"
    return "未分類（要確認）"


NAME = [(r"^kpart_", "部分全体論（種類の層）"), (r"^kdep_", "存在論的依存の理論（種類の層）"),
        (r"^(closed_|op_|in_op)", "普遍代数"), (r"^narrow_", "部分型と変性"),
        (r"(^above_|acyclic|ancestor)", "順序の理論"), (r"(^one_|unique)", "一意性"),
        (r"(truth|world)", "真理述語・可能世界"), (r"(layered|visible|^use_)", "モジュール")]
GIVEN3 = {"unique_names": "一意名仮説（UNA）", "frame": "フレーム公理", "step": "操作的意味論", "halt": "操作的意味論",
          "no_confusion": "一意名仮説（UNA）の一種（仮）"}

rows = []
for n, L in laws.items():
    rels = {a["is"] for k in ("assume", "derive", "require") for a in L[k]}
    ax2 = "定義の規則" if L["derive"] and not L["require"] else "整合性制約"
    if rels <= BASE:
        ax1 = "基礎の関係（両方の世界）"
        ax3 = shape3(n, L) + "（式の形）"
    else:
        cs = set()
        for r in rels:
            cs |= cat.get(r, {"不明"})
        ax1 = "・".join(sorted(cs))
        ax3 = next((t + "（名前による仮の分類）" for p, t in NAME if re.search(p, n)), "未分類（要確認）")
    rows.append((n, L["dom"], ax2, ax1, ax3, formula(L)))
for k, dom in given:
    rows.append((k, dom, "検査器が与える意味", "実行", GIVEN3.get(k, "未分類（要確認）"), f"（式なし）{disp.get(k)}"))

c2 = collections.Counter(r[2] for r in rows)
c1 = collections.Counter(r[3] for r in rows)
c3 = collections.Counter(re.sub(r"（.*?）$", "", r[4]) for r in rows)
md = ["# 実験F 結果（一度目の分類。自動生成。基準は README）\n",
      f"法則 {len(rows)} 件（law_rule {len(laws)}、law_given {len(given)}）。いまはすべて公理（他から導いていない）。\n",
      "## 軸2: 規則としての役割", *[f"- {k}: {v}" for k, v in c2.most_common()], "",
      "## 軸1: 何について述べるか（区分の組ごと）", *[f"- {k}: {v}" for k, v in c1.most_common()], "",
      "## 軸3: 依拠する理論", *[f"- {k}: {v}" for k, v in c3.most_common()], "",
      "## 導かれる関係の区分（軸1の広げた結果）", *[f"- {r}: {'・'.join(sorted(cat.get(r, {'不明'})))}" for r in sorted(heads)], "",
      "## 全件", "| 法則 | 領域 | 軸2 | 軸1 | 軸3 | 式 |", "|---|---|---|---|---|---|"]
md += [f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | `{r[5]}` |" for r in rows]
(OUT / "results.md").write_text("\n".join(md) + "\n", encoding="utf-8")
print("\n".join(md[:60]))
