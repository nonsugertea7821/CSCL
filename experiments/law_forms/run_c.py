"""手順 C（各法則の前提の形）。使い方: python3 -I experiments/law_forms/run_c.py → results/summary_c.json。判定はしない。
検査器が読む法則のうち、求める文が same・r_differ・r_mod_differ のものについて、前提と求める文の関係名と変数を並べる。"""
import contextlib, io, json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent; ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
with contextlib.redirect_stdout(io.StringIO()):
    import type_checker as tc
    T, O, _ = tc.build()
short = tc.short
fmt = lambda a: ("¬" if a.get("neg") else "") + short(a["is"]) + "(" + ", ".join(str(a[k]) for k in ("from", "to") if a.get(k) is not None) + ")"
rows = {}
for i, l in O["laws"].items():
    req = [short(a["is"]) for a in l["require"] if isinstance(a, dict)]
    key = "same" if any(short(a["is"]) == "same" and not a.get("neg") for a in l["require"] if isinstance(a, dict)) and not l["derive"] else "r_differ" if "r_differ" in req else "r_mod_differ" if "r_mod_differ" in req else None
    if key and l["kind"] == "law_rule" and l["require"]:
        rows[i] = {"求める文の関係": key, "前提": [fmt(a) for a in l["assume"]], "求める文": [fmt(a) for a in l["require"]], "表示": l["display"]}
(HERE / "results").mkdir(exist_ok=True)
(HERE / "results" / "summary_c.json").write_text(json.dumps(rows, ensure_ascii=False, indent=1), encoding="utf-8")
for i, r in rows.items(): print(i, r["求める文の関係"], "|", " ∧ ".join(r["前提"]), "⇒", " ∧ ".join(r["求める文"]))
print(len(rows))
