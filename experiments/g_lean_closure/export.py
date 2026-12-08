"""実験G 手順1: 種の文、規則、Python が閉じた結果を JSON に書き出す。使い方: python export.py <出力ディレクトリ>"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402

T, O, Dm = tc.build()
assert not tc.errors
V = tc.variables(O)
rules = tc.law_rules(O)
seed_items = T.syntax_facts()
F = tc.Facts(seed_items)
seed = [(r, xs) for r, xss in F.by.items() for xs in xss]
st, bad = tc.strata(rules)
assert not bad
tc.evaluate(rules, F, V)
closed = [(r, xs) for r, xss in F.by.items() for xs in xss]

elem, rels = {}, {}


def E(x):
    return elem.setdefault((type(x).__name__, x), len(elem))


def R(r):
    return rels.setdefault(r, len(rels))


def count_of(c):
    w = c.want
    if isinstance(w, dict):
        (op, arg), = w.items()
        return [op, arg] if op in ("gt", "ge", "lt", "le") else ["any", 0]
    return ["eq", w]


def enc_atom(f, vid):
    neg, rel, args = tc.atom(f)
    c = tc.counted(f)
    return {"n": 1 if neg else 0, "r": R(rel), "c": count_of(c) if c else None,
            "a": [(-(vid[a] + 1) if a in V else E(a)) for a in args]}


out_rules, skipped = [], []
for lid, l in rules:
    names = []
    for k in ("assume", "derive", "require"):
        for f in l[k]:
            for a in tc.atom(f)[2]:
                if a in V and a not in names:
                    names.append(a)
    vid = {a: i for i, a in enumerate(names)}
    assume = [enc_atom(f, vid) for f in l["assume"]]
    assume.sort(key=lambda a: 0 if (a["n"] == 0 and a["c"] is None) else 1)   # compile_atoms と同じ（安定な並べ替え）
    level = None
    if l["derive"]:
        lv = {st[tc.atom(f)[1]] for f in l["derive"]}
        level = lv.pop() if len(lv) == 1 else -1   # 導く関係の層が割れる規則は、型検査器の evaluate が飛ばす
        if level == -1:
            skipped.append(lid)
    out_rules.append({"id": lid, "level": level, "nv": len(names), "vn": [E(a) for a in names],
                      "assume": assume, "derive": [enc_atom(f, vid) for f in l["derive"]],
                      "require": [enc_atom(f, vid) for f in l["require"]],
                      "dom": O["_idom"].get(lid)})

enc = lambda items: [[R(r), *[E(x) for x in xs]] for r, xs in items]
data = {"seed": enc(seed), "py": enc(closed), "rules": out_rules}
data["rels"] = [r for r, _ in sorted(rels.items(), key=lambda kv: kv[1])]
data["elems"] = [str(x) for (_, x), _ in sorted(elem.items(), key=lambda kv: kv[1])]
data["strata"] = {r: v for r, v in st.items()}
(OUT / "world.json").write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
print(f"seed {len(seed)} closed {len(closed)} rules {len(out_rules)} skipped(level split) {skipped} "
      f"elems {len(elem)} rels {len(rels)}")
