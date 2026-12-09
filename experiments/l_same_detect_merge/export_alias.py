"""実験L 手順1: CMT の体系の写しに別名を足し、実験Gと同じ形式で world_<段>.json を書き出す。
使い方: python export_alias.py <段: base|d0|d1> <出力ディレクトリ> [CMT のルート]
別名の足し方と構造の類は、CMT の exp/experiments/sys_same_by_structure.py の関数をそのまま読み込んで使う。"""
import contextlib
import importlib.util
import io
import json
import shutil
import sys
import tempfile
from pathlib import Path

import yaml

stage, OUT = sys.argv[1], Path(sys.argv[2]).resolve()
CMT = Path(sys.argv[3] if len(sys.argv) > 3 else "/home/user/cmt").resolve()
OUT.mkdir(parents=True, exist_ok=True)
spec = importlib.util.spec_from_file_location("sbs", CMT / "exp/experiments/sys_same_by_structure.py")
sbs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbs)

src = CMT / "exp/src/subj.yaml"
text = src.read_text(encoding="utf-8")
nodes = yaml.safe_load(text)["nodes"]
xs, verbs, add = sbs.aliases(nodes, stage)
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    shutil.copy(CMT / "cscl.yaml", tmp / "cscl.yaml")
    shutil.copytree(CMT / "cscl", tmp / "cscl", ignore=shutil.ignore_patterns("__pycache__"))
    (tmp / "exp").mkdir()
    shutil.copytree(CMT / "exp/src", tmp / "exp/src", ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(CMT / "exp/tests", tmp / "exp/tests")
    if add:
        (tmp / "exp/src/subj.yaml").write_text(sbs.inject(text, add), encoding="utf-8")
    sys.path[:0] = [str(tmp / "cscl/bootstrap/type_checker")]
    sys.argv = sys.argv[:1]
    with contextlib.redirect_stdout(io.StringIO()):
        import type_checker as tc
        T, O, Dm = tc.build()
    errs = list(tc.errors)
    N = dict(T.N)
    V = tc.variables(O)
    rules = tc.law_rules(O)
    seed_items = T.syntax_facts()
    F = tc.Facts(seed_items)
    seed = [(r, xs_) for r, xss in F.by.items() for xs_ in xss]
    st, bad = tc.strata(rules)
    assert not bad
    tc.evaluate(rules, F, V)
    closed = [(r, xs_) for r, xss in F.by.items() for xs_ in xss]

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

    out_rules = []
    for lid, l in rules:
        names = []
        for k in ("assume", "derive", "require"):
            for f in l[k]:
                for a in tc.atom(f)[2]:
                    if a in V and a not in names:
                        names.append(a)
        vid = {a: i for i, a in enumerate(names)}
        assume = [enc_atom(f, vid) for f in l["assume"]]
        assume.sort(key=lambda a: 0 if (a["n"] == 0 and a["c"] is None) else 1)
        level = None
        if l["derive"]:
            lv = {st[tc.atom(f)[1]] for f in l["derive"]}
            level = lv.pop() if len(lv) == 1 else -1
        out_rules.append({"id": lid, "level": level, "nv": len(names), "vn": [E(a) for a in names],
                          "assume": assume, "derive": [enc_atom(f, vid) for f in l["derive"]],
                          "require": [enc_atom(f, vid) for f in l["require"]],
                          "dom": O["_idom"].get(lid)})
    enc = lambda items: [[R(r), *[E(x) for x in xs_]] for r, xs_ in items]
    data = {"seed": enc(seed), "py": enc(closed), "rules": out_rules}
    data["rels"] = [r for r, _ in sorted(rels.items(), key=lambda kv: kv[1])]
    data["elems"] = [str(x) for (_, x), _ in sorted(elem.items(), key=lambda kv: kv[1])]
    data["strata"] = {r: v for r, v in st.items()}
    names, by, cls, rounds = sbs.partition(N)
    data["classes"] = [v for v in by.values() if len(v) > 1]
    data["alias_pairs"] = [[f"subj.{x}", f"subj.{x}{sbs.SUF}"] for x in xs if f"subj.{x}{sbs.SUF}" in N]
    data["n_nodes"], data["n_classes"] = len(names), len(by)
    data["tc_errors"] = errs
    data["one_name_pairs"] = [sorted(p) for p in (sbs.pair_of(e) for e in errs) if p]
(OUT / f"world_{stage}.json").write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
print(stage, f"seed {len(seed)} closed {len(closed)} rules {len(out_rules)} elems {len(elem)} errors {len(errs)} "
      f"alias_pairs {len(data['alias_pairs'])} classes>1 {len(data['classes'])} one_name_pairs {len(data['one_name_pairs'])}")
