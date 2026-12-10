"""手で作った小さなノード集合で、案ごとの判定（2つのノードが同じ領域を指すか）を比べる。
ライブラリには重複がなく、案の違いが出ないため、結果を見たあとに足した（理由は commit のメッセージ）。使い方: python -I probes.py"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as R

K = {"extends": "root"}
BASE = {"root": {}, "K": {"extends": "root"}, "K2": {"extends": "root", "mod": {"of": ["r", "from"], "with": "W"}}, "W": {"extends": "root"}, "W2": {"extends": "root"},
        "r": {"extends": "root"}}
m1 = {"of": ["r", "from"], "with": "W"}
m2 = {"of": ["r", "to"], "with": "W"}

PROBES = [
    ("P1 mod の中の並び替え（with が2つの値）", {"x": {"extends": "K", "mod": {"of": ["r", "from"], "with": "W", "at": ["a", "b"]}},
                                              "y": {"extends": "K", "mod": {"of": ["r", "from"], "with": "W", "at": ["b", "a"]}}}),
    ("P2 親と、何も足さない子", {"x": {"extends": "K", "mod": m1}, "y": {"extends": "x"}}),
    ("P3 同じ制約を、親で足すか子で足すか", {"x": {"extends": "K", "mod": m1}, "z": {"extends": "K"},
                                          "y": {"extends": "z", "mod": m1}}),
    ("P4 別名の with（W と W2 は同じ式）", {"x": {"extends": "K", "mod": {"of": ["r", "from"], "with": "W"}},
                                         "y": {"extends": "K", "mod": {"of": ["r", "from"], "with": "W2"}}}),
    ("P5 一方が制約を余分にもつ", {"x": {"extends": "K", "mod": m1}, "y": {"extends": "K", "mod": m2}}),
    ("P6 親が違い、制約が同じ", {"x": {"extends": "K", "mod": m1}, "y": {"extends": "K2", "mod": m1}}),
    ("P7 親の鎖の長さが違い、積は同じ", {"p": {"extends": "K", "mod": m1}, "x": {"extends": "p", "mod": m2},
                                       "q": {"extends": "K", "mod": m2}, "y": {"extends": "q", "mod": m1}}),
]


def verdicts(nodes):
    R.N.clear(); R.N.update(BASE); R.N.update(nodes)
    S_ = R.T.sig_classes(R.N)
    out = {"S": S_, "R1": R.refine(R.R1), "R2": R.refine(R.R2)}
    return out


def pairs(nodes):
    ks = [k for k in nodes if k in ("x", "y")]
    return ("x", "y")


if __name__ == "__main__":
    rows = []
    for name, nodes in PROBES:
        v = verdicts(nodes)
        row = {"probe": name, **{a: v[a]["x"] == v[a]["y"] for a in v}}
        if name.startswith("P7"):
            row = {"probe": name, **{a: v[a]["x"] == v[a]["y"] for a in v}}
        rows.append(row)
        print(f"{name:42} S:{row['S']!s:5} R1:{row['R1']!s:5} R2:{row['R2']!s:5}")
    json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/probes.json"), "w"), ensure_ascii=False, indent=1)
