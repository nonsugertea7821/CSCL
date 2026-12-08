"""実験D（README.md の手順）。使い方: python run.py <BFO のディレクトリ> <出力ディレクトリ>"""
import collections
import glob
import json
import re
import sys
from pathlib import Path

import yaml

BFO = Path(sys.argv[1]).resolve() / "21838-2/common-logic"
OUT = Path(sys.argv[2]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
ROOT = Path(__file__).resolve().parents[2]


# ---------- S 式 ----------
def parse(s, i=0):
    while s[i].isspace():
        i += 1
    if s[i] == "(":
        out, i = [], i + 1
        while True:
            while s[i].isspace():
                i += 1
            if s[i] == ")":
                return out, i + 1
            x, i = parse(s, i)
            out.append(x)
    j = i
    if s[i] == '"':
        j = s.index('"', i + 1) + 1
    else:
        while not s[j].isspace() and s[j] not in "()":
            j += 1
    return s[i:j], j


def axioms():
    out = []
    for f in sorted(glob.glob(str(BFO / "*.cl"))):
        txt = Path(f).read_text(encoding="utf-8")
        for m in re.finditer(r"\(cl:comment\s+'(.*?)'\s*\n", txt, re.S):
            label = m.group(1).strip()
            if label.startswith("BFO 2020"):
                continue
            try:
                form, _ = parse(txt, m.end())
            except (IndexError, ValueError):
                continue
            if isinstance(form, list) and form and form[0] in ("forall", "if", "iff", "exists", "and", "not", "or", "="):
                out.append((Path(f).name, label, form))
    return out


def strip(f):
    while isinstance(f, list) and f and f[0] == "forall":
        f = f[2]
    return f


def conj(x):
    return x[1:] if isinstance(x, list) and x and x[0] == "and" else [x]


def atom(x):
    return isinstance(x, list) and x and isinstance(x[0], str) and x[0] not in ("and", "or", "not", "if", "iff", "forall", "exists", "=")


def props_of(f):
    """公理 f から (関係, 性質, 補足) の列を返す。構造だけを見る。"""
    f = strip(f)
    out = []
    if not isinstance(f, list):
        return out
    if f[0] == "iff" and len(f) == 3 and atom(f[1]) and atom(f[2]):
        a, b = f[1], f[2]
        if len(a) >= 3 and len(b) >= 3 and a[1] == b[2] and a[2] == b[1] and a[3:] == b[3:] and a[0] != b[0]:
            out.append((a[0], "inverse", b[0]))
        return out
    if f[0] == "not" and atom(f[1]) and len(f[1]) >= 3 and f[1][1] == f[1][2]:
        out.append((f[1][0], "irreflexive", ""))
        return out
    if atom(f) and len(f) >= 3 and f[1] == f[2]:
        out.append((f[0], "reflexive", "無条件"))
        return out
    if f[0] != "if" or len(f) != 3:
        return out
    ant, con = conj(f[1]), f[2]
    if atom(con) and len(con) >= 3 and con[1] == con[2] and con[0] != "=":
        out.append((con[0], "reflexive", "条件つき: " + json.dumps(f[1], ensure_ascii=False)[:120]))
    if len(ant) == 2 and all(atom(x) and len(x) >= 3 for x in ant) and isinstance(con, list) and len(con) >= 3:
        (r1, a1, b1, *t1), (r2, a2, b2, *t2) = ant
        if atom(con) and r1 == r2 == con[0] and b1 == a2 and con[1] == a1 and con[2] == b2 and t1 == t2 == con[3:]:
            out.append((r1, "transitive", "時点つき" if t1 else ""))
        if r1 == r2 and a1 == b2 and b1 == a2 and t1 == t2 and con[0] == "=" and {con[1], con[2]} == {a1, b1}:
            out.append((r1, "antisymmetric", "時点つき" if t1 else ""))
    if len(ant) == 1 and atom(ant[0]) and len(ant[0]) >= 3:
        r, a, b, *t = ant[0]
        if isinstance(con, list) and con[0] == "not" and atom(con[1]) and con[1][0] == r and con[1][1:3] == [b, a]:
            out.append((r, "asymmetric", "時点つき" if t else ""))
        if atom(con) and con[0] == r and len(con) >= 3 and con[1:3] == [b, a]:
            out.append((r, "symmetric", "時点つき" if t else ""))
        if atom(con) and con[0] == "exists-at" and len(con) >= 2 and con[1] in (a, b):
            out.append((r, "existence_propagation", "to" if con[1] == b else "from"))
    return out


# ---------- BFO ----------
ax = axioms()
all_atoms = collections.defaultdict(collections.Counter)
mention = collections.defaultdict(list)


def walk(x, label):
    if isinstance(x, list):
        if atom(x):
            all_atoms[x[0]][len(x) - 1] += 1
            mention[x[0]].append(label)
        for y in x:
            walk(y, label)


for fname, label, form in ax:
    walk(form, label)
bfo = collections.defaultdict(lambda: collections.defaultdict(list))
for fname, label, form in ax:
    for r, p, extra in props_of(form):
        bfo[r][p].append({"axiom": label, "extra": extra})
n_unmatched = sum(1 for _, _, f in ax if not props_of(f))

# ---------- CSCL ----------
BASE = ["same", "above", "exists", "refer", "depend", "part", "after", "involve"]
laws = collections.OrderedDict()
for f in sorted(glob.glob(str(ROOT / "cscl/library/*/*.yaml"))):
    d = yaml.safe_load(open(f, encoding="utf-8"))
    for fa in d.get("facts") or []:
        if isinstance(fa, dict) and fa.get("is") in ("v_assume", "v_require", "v_derive"):
            laws.setdefault(fa["from"], {"assume": [], "derive": [], "require": []})
            laws[fa["from"]][fa["is"][2:]].append(fa["to"])
cscl = collections.defaultdict(lambda: collections.defaultdict(list))
for n, L in laws.items():
    rs = {a.get("is") for k in ("assume", "derive", "require") for a in L[k] if isinstance(a, dict)}
    if not rs <= set(BASE):
        continue
    A = L["assume"]
    C = L["derive"] + L["require"]
    kind = "導く" if L["derive"] else "要求"
    g = lambda a, s: a.get(s)
    if len(A) == 2 and len(C) == 1 and all(a.get("is") == C[0].get("is") for a in A) and not C[0].get("neg"):
        a1, a2 = A
        if g(a1, "to") == g(a2, "from") and g(C[0], "from") == g(a1, "from") and g(C[0], "to") == g(a2, "to"):
            cscl[C[0]["is"]]["transitive"].append({"law": n, "kind": kind})
    if len(A) == 2 and len(C) == 1 and C[0].get("is") == "same" and all(a.get("is") == A[0].get("is") for a in A):
        if g(A[0], "from") == g(A[1], "to") and g(A[0], "to") == g(A[1], "from"):
            cscl[A[0]["is"]]["antisymmetric"].append({"law": n, "kind": kind})
    if len(A) == 1 and len(C) == 1 and C[0].get("neg") and C[0].get("is") == A[0].get("is") and g(C[0], "from") == g(A[0], "to") and g(C[0], "to") == g(A[0], "from"):
        cscl[A[0]["is"]]["asymmetric"].append({"law": n, "kind": kind})
    if len(A) == 2 and len(C) == 1 and C[0].get("is") == "exists":
        e = [a for a in A if a.get("is") == "exists"]
        r = [a for a in A if a.get("is") != "exists"]
        if len(e) == 1 and len(r) == 1 and g(e[0], "from") == g(r[0], "from") and g(C[0], "from") == g(r[0], "to"):
            cscl[r[0]["is"]]["existence_propagation"].append({"law": n, "kind": kind})
    if len(A) == 1 and len(C) == 1 and {A[0].get("is"), C[0].get("is")} == {"exists", "same"}:
        cscl["same" if A[0].get("is") == "same" else "exists"]["reflexive_iff_exists"].append({"law": n, "kind": kind})

# ---------- 出力 ----------
CAND = {"part": ["continuant-part-of", "occurrent-part-of"], "after": ["precedes"],
        "depend": ["specifically-depends-on", "generically-depends-on"],
        "involve": ["participates-in", "has-participant"], "exists": ["exists-at"], "same": [], "above": ["instance-of"], "refer": []}
about = sorted(r for r in all_atoms if re.search(r"about|refer|denot|represent", r))
PROPS = ["transitive", "antisymmetric", "asymmetric", "symmetric", "reflexive", "irreflexive", "existence_propagation"]
res = {"n_axioms_read": len(ax), "n_axioms_no_template": n_unmatched, "names_matching_about_refer": about,
       "bfo": {}, "unmatched_axioms_by_relation": None, "cscl": {k: {p: v for p, v in cscl[k].items()} for k in BASE}}
for rel in sorted({c for v in CAND.values() for c in v}):
    res["bfo"][rel] = {"arity": dict(all_atoms[rel]), "n_axioms_mentioning": len(set(mention[rel])),
                       "props": {p: v for p, v in bfo[rel].items()}}
# 追加（結果を見たあとに足した。理由: 型に当たらなかった公理が、BFO に無いのか、型に当たらないだけなのかを、人が読んで分けるため）
unmatched = collections.defaultdict(list)
for fname, label, form in ax:
    if props_of(form):
        continue
    names = set()
    walk_names = []
    def collect(x):
        if isinstance(x, list):
            if atom(x):
                names.add(x[0])
            for y in x:
                collect(y)
    collect(form)
    for rel in {c for v in CAND.values() for c in v}:
        if rel in names:
            unmatched[rel].append(label)
res_unmatched = {k: v for k, v in unmatched.items()}
res["unmatched_axioms_by_relation"] = res_unmatched
(OUT / "results.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")

md = ["# 実験D 結果（自動生成。解釈は含まない）\n", f"BFO の公理 {len(ax)} 件を読み、{n_unmatched} 件は型に当たらなかった。\n",
      f"BFO の関係名に about・refer・denot・represent を含むもの: {about or 'なし'}\n"]
for c in BASE:
    md.append(f"## CSCL `{c}`")
    cp = res["cscl"][c]
    md.append("CSCL の法則の形: " + (", ".join(f"{p}（{'・'.join(x['law']+'/'+x['kind'] for x in v)}）" for p, v in cp.items()) or "基礎の関係だけの法則に出る性質なし"))
    for b in CAND[c]:
        e = res["bfo"][b]
        ps = ", ".join(f"{p}[{len(v)}]" + ("（時点つき）" if any(x["extra"] == "時点つき" for x in v) else "") for p, v in e["props"].items()) or "取り出せた性質なし"
        md.append(f"- BFO `{b}`: 引数の個数 {e['arity']}、公理 {e['n_axioms_mentioning']} 件に出る。性質: {ps}")
    md.append("")
md.append("## 型に当たらなかった公理の文面（候補の関係が出るもの。人が読む）")
for rel, labels in sorted(res_unmatched.items()):
    md.append(f"### {rel}（{len(labels)} 件）")
    md.extend(f"- {l}" for l in labels)
(OUT / "results.md").write_text("\n".join(md), encoding="utf-8")
print("\n".join(md))
