"""実験R 手順2: ライブラリの法則（cscl.yaml の law_rule）の前提の形を書き出す。
各行: 法則の名前 と、前提の原子の符号（0=関係の原子、1=関係の原子の否定、2=same の否定（≠）、3=個数の限定、4=same の肯定）。
Python 側の判定（前提が 0 と 1 だけか）も、同時に出す。"""
import os, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
os.environ["CSCL_CONFIG"] = "cscl.yaml"
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
sys.argv = sys.argv[:1]
import type_checker as tc
T, O, _ = tc.build()
out, py = [], {}
for lid, l in tc.law_rules(O):
    codes = []
    for f in l["assume"]:
        neg, rel, args = tc.atom(f)
        if tc.counted(f): c = 3
        elif rel == "same": c = 2 if neg else 4
        else: c = 1 if neg else 0
        codes.append(c)
    out.append(f"{lid} " + " ".join(map(str, codes)))
    py[lid] = all(c in (0, 1) for c in codes)
Path(__file__).parent / "results" / "laws.txt".write_text("\n".join(out) + "\n")
print("法則", len(out), "Python: 前提が原子と原子の否定だけ", sum(py.values()))
(Path(__file__).parent / "results" / "laws_py.txt").write_text("\n".join(f"{k} {int(v)}" for k, v in py.items()) + "\n")
