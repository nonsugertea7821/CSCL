"""実験F 二度目の分類（README の「二度目の分類」の基準）。使い方: python classify2.py <出力ディレクトリ>"""
import collections
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402

CAP = 200000   # 1つの法則で見る束縛の数の上限
T, O, Dm = tc.build()
assert not tc.errors, tc.errors[:3]
V = tc.variables(O)
rules = tc.law_rules(O)
F = tc.Facts(T.syntax_facts())
tc.evaluate(rules, F, V)   # 導く文を足して閉じる（F が増える）

POS, BOOL = {"from", "to", "new", "self"}, {"true", "false"}
PREFIX = [("ifact ", "事実の行"), ("kind_fact ", "種類どうしの事実"), ("collect ", "種類の集まり"),
          ("holds_part ", "動詞の部分"), ("class ", "式の類"), ("val ", "値の式"), ("cmp ", "値の式")]


def sort_of(x):
    if isinstance(x, bool):
        return "真偽値"
    if isinstance(x, int):
        return "番号"
    if not isinstance(x, str):
        return "その他の文字列"
    if x in POS:
        return "位置"
    if x in BOOL:
        return "真偽値"
    if x in T.N:
        if T.is_verb(x):
            return "動詞"
        return "名前を付けた限定" if "of" in T.N[x] else "概念"
    if x in O["domains"]:   # 領域と法則の名前は個体でもあるので、先に見る
        return "領域"
    if x in O["laws"]:
        return "法則"
    if x in T.I or x in V:
        return "個体"
    if x in T.AX:
        return "軸"
    if x in O.get("_bdom", {}):
        return "基礎の語"
    for p, s in PREFIX:
        if x.startswith(p):
            return s
    if re.search(r"(^|\n)of:", x):
        return "限定の式"
    if re.fullmatch(r"[a-z_]+:[^\s:]+", x):
        return "綴り"
    return "その他の文字列"


EXT = {}
for ext, ss in {"ABox": "個体 事実の行", "TBox": "概念 種類どうしの事実 種類の集まり", "RBox": "動詞 動詞の部分 基礎の語",
                "式": "名前を付けた限定 限定の式 式の類 値の式 位置 番号 真偽値", "字句": "綴り その他の文字列",
                "軸": "軸", "モジュール": "領域 法則"}.items():
    for s in ss.split():
        EXT[s] = ext
ORDER = ["ABox", "TBox", "RBox", "式", "字句", "軸", "モジュール"]

# 関係の位置ごとに、閉じた世界に現れる要素の種類
possorts = collections.defaultdict(set)
for rel, xss in F.by.items():
    for xs in xss:
        for i, x in enumerate(xs):
            possorts[(rel, i)].add(sort_of(x))


def atoms(fs):
    out = []
    for f in fs:
        neg, rel, args = tc.atom(f)
        out.append((neg, rel, args, tc.counted(f) is not None))
    return out


def var_sorts(lid, l):
    """変数 → 取った要素の種類の集まり。束縛がなければ位置からの共通部分。"""
    seen, n = collections.defaultdict(set), 0
    for b in tc.matches(l["assume"], F, V):
        n += 1
        for v, x in b.items():
            seen[v].add(sort_of(x))
        if n >= CAP:
            break
    vs = {a for _, _, args, _ in atoms(l["assume"] + l["derive"] + l["require"]) for a in args if a in V}
    if n:
        return {v: seen.get(v, set()) for v in sorted(vs)}, n, "束縛から"
    res = {}
    for v in sorted(vs):
        s = None
        for neg, rel, args, c in atoms(l["assume"]):
            if neg or c or rel == "same":
                continue
            for i, a in enumerate(args):
                if a == v:
                    s = possorts[(rel, i)] if s is None else s & possorts[(rel, i)]
        res[v] = s or set()
    return res, 0, "位置から（束縛なし）"


heads = {tc.atom(f)[1] for _, l in rules for f in l["derive"]}
used = {tc.atom(f)[1] for _, l in rules for k in ("assume", "derive", "require") for f in l[k]}
inputs = used - heads
STEP = {"part": "部分全体論", "depend": "存在論的依存の理論", "extends": "部分型（上位から受け継ぐ）",
        "above": "部分型（上位から受け継ぐ）", "after": "順序の理論"}


def step_theory(rel):
    if rel in STEP and rel not in heads:
        return STEP[rel]
    if rel in heads:
        found = {r for _, l in rules if any(tc.atom(f)[1] == rel for f in l["derive"])
                 for r in (tc.atom(p)[1] for p in l["assume"]) if r in STEP and r in inputs}
        if len(found) == 1:
            return STEP[found.pop()]
    if rel in STEP:
        return STEP[rel]
    return "普遍代数（関係について閉じた集合）"


def shapes(l):
    A, D, R = atoms(l["assume"]), atoms(l["derive"]), atoms(l["require"])
    out = []
    pos_rels = [rel for neg, rel, _, _ in A if not neg]
    avars = {a for _, _, args, _ in A for a in args if a in V}
    # 推移
    trans = False
    C = D + R
    if len(C) == 1 and len(A) == 2 and not C[0][0] and all(not a[0] and a[1] == C[0][1] and len(a[2]) == 2 for a in A):
        (_, _, (a, b), _), (_, _, (c, d), _) = A
        h = C[0][2]
        if (b == c and h == (a, d)) or (d == a and h == (c, b)):
            out.append(("推移", "順序の理論"))
            trans = True
    # 再帰による伝播
    for _, h, _, _ in D:
        if not trans and h in pos_rels:
            paths = sorted({r for r in pos_rels if r != h and r != "same"})
            th = sorted({step_theory(r) for r in paths}) or ["普遍代数（関係について閉じた集合）"]
            out.append((f"再帰による伝播（道: {', '.join(paths) or 'なし'}）", "・".join(th)))
            break
    # 反対称・関数性（same を導く／求める）
    for neg, rel, args, _ in D + R:
        if rel != "same" or neg or len(args) != 2:
            continue
        x, y = args
        bins = [(r, g) for n, r, g, _ in A if not n and len(g) == 2 and r != "same"]
        for (r1, g1) in bins:
            for (r2, g2) in bins:
                if r1 != r2 or g1 == g2:
                    continue
                if g1 == (x, y) and g2 == (y, x):
                    out.append(("反対称", "順序の理論"))
                if (g1[0] == g2[0] and {g1[1], g2[1]} == {x, y}) or (g1[1] == g2[1] and {g1[0], g2[0]} == {x, y}):
                    out.append(("関数性", "一意性（関数的依存）"))
    # 非反射・非対称
    for neg, rel, args, _ in R + D:
        if not neg or len(args) != 2:
            continue
        if args[0] == args[1] and rel != "same":
            out.append(("非反射・非対称", "順序の理論"))
        elif rel == "same" and any(not n and len(g) == 2 and set(g) == set(args) for n, r, g, _ in A):
            out.append(("非反射・非対称", "順序の理論"))
        elif any(not n and r == rel and g == (args[1], args[0]) for n, r, g, _ in A):
            out.append(("非反射・非対称", "順序の理論"))
    if D and any(a[0] for a in A):
        out.append(("否定の前提", "閉世界仮定（層に分けた否定）"))
    if R and any(a in V and a not in avars for _, _, args, _ in R for a in args):
        out.append(("存在の要求", "∀∃ の制約"))
    if R and all(r[0] for r in R):
        out.append(("禁止", "否定の制約"))
    if any(c for *_, c in A + R):
        out.append(("個数の限定", "基数の制約"))
    if not out:
        out.append(("結合による定義", "関係代数（依拠する理論なし）") if D and not R else ("その他の制約", "未分類（要確認）"))
    return list(dict.fromkeys(out))


def at(f):
    neg, rel, args = tc.atom(f)
    extra = "".join(f"[{k}={f[k]}]" for k in f if k not in ("is", "from", "to", "neg"))
    return ("¬" if neg else "") + f"{rel}({','.join(map(str, args))}){extra}"


def formula(l):
    return (" ∧ ".join(at(a) for a in l["assume"]) or "⊤") + " → " + " ∧ ".join(at(a) for a in l["derive"] + l["require"])


GIVEN3 = {"unique_names": "一意名仮説（UNA）", "frame": "フレーム公理", "step": "操作的意味論", "halt": "操作的意味論",
          "no_confusion": "一意名仮説（UNA）の一種（仮）"}
rows, c1, c1s, c3, c3t, how = [], collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter()
dom_of = O["_idom"]
for lid, l in rules:
    vs, n, src = var_sorts(lid, l)
    how[src] += 1
    ss = set().union(*vs.values()) if vs else set()
    ext = [e for e in ORDER if any(EXT[s] == e for s in ss)]
    ax1 = "・".join(ext) if ext else "当たる束縛なし"
    if n == 0 and ext:
        ax1 += "（位置から）"
    c1[ax1] += 1
    for e in ext:
        c1s[e] += 1
    sh = shapes(l)
    for s, t in sh:
        c3[re.sub(r"（道: .*）", "", s)] += 1
    for t in {t for _, t in sh}:
        c3t[t] += 1
    ax2 = "定義の規則" if l["derive"] and not l["require"] else "整合性制約"
    vtxt = "; ".join(f"{v}: {'・'.join(sorted(s)) or '—'}" for v, s in vs.items())
    rows.append((lid, dom_of.get(lid), ax2, ax1, vtxt, "; ".join(f"{s} → {t}" for s, t in sh),
                 f"{n}{'+' if n >= CAP else ''}", formula(l)))
given = [lid for lid, l in O["laws"].items() if l["kind"] == "law_given"]
for lid in given:
    rows.append((lid, dom_of.get(lid), "検査器が与える意味", "実行", "—", f"（式なし） → {GIVEN3.get(lid, '未分類（要確認）')}", "—",
                 "（式なし）" + O["laws"][lid].get("display", "")))
    c3t[GIVEN3.get(lid, "未分類（要確認）")] += 1

md = ["# 実験F 結果（二度目の分類。自動生成。基準は README の「二度目の分類」）\n",
      f"法則 {len(rows)} 件（law_rule {len(rules)}、law_given {len(given)}）。閉じた記法の世界の文: "
      f"{sum(len(x) for x in F.by.values())} 件、関係 {len(F.by)} 個。束縛の上限は1法則 {CAP}。\n",
      "## 軸1: 外部の区分の組（law_rule）", *[f"- {k}: {v}" for k, v in c1.most_common()], "",
      "## 軸1: 区分ごとの、それを含む法則の数（law_rule。重複して数える）", *[f"- {e}: {c1s[e]}" for e in ORDER], "",
      "## 軸1: 変数の種類をどこから得たか", *[f"- {k}: {v}" for k, v in how.most_common()], "",
      "## 軸3: 形ごとの法則の数（1法則が複数の形に当たる）", *[f"- {k}: {v}" for k, v in c3.most_common()], "",
      "## 軸3: 理論ごとの法則の数（1法則が複数の理論に当たる。law_given を含む）", *[f"- {k}: {v}" for k, v in c3t.most_common()], "",
      "## 全件", "| 法則 | 領域 | 軸2 | 軸1 | 変数の要素の種類 | 軸3（形 → 理論） | 束縛の数 | 式 |",
      "|---|---|---|---|---|---|---|---|"]
md += ["| " + " | ".join(str(c).replace("|", "\\|") for c in r[:7]) + f" | `{r[7]}` |" for r in rows]
(OUT / "results2.md").write_text("\n".join(md) + "\n", encoding="utf-8")
print("\n".join(md[:70]))
