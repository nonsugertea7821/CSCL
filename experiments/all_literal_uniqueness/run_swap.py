#!/usr/bin/env python3
"""2回目の手順（1回目の結果を見たあとに足した）: VF2 で判定できなかった組を、名前の入れ替えで確かめる。
a・b の名前を、全データ（ノード・個体・軸・基礎の関係・文法・実行・事実）の、キーと値の両方で入れ替えて、
データが完全に一致するなら、a・b は、名前だけが違う（十分条件）。一致しなければ、この手順では判定できない（異なるとは言わない）。"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "primitive_ambiguity"))
import run as R

O, SKIP, short = R.O, R.SKIP, R.short
SECTS = ("nodes", "individuals", "axes", "base", "grammar", "runtime")


def swap_equal(a, b):
    def sw(x):
        if isinstance(x, dict):
            return {sw(k): sw(v) for k, v in x.items()}
        if isinstance(x, list):
            return [sw(i) for i in x]
        if isinstance(x, str):
            s = short(x)
            return b if s == a else a if s == b else x
        return x

    def canon(swap):
        out = []
        for sect in SECTS:
            for k, v in O[sect].items():
                v = {kk: vv for kk, vv in v.items() if kk not in SKIP} if isinstance(v, dict) else v
                kk = k
                if swap:
                    v = sw(v)
                    kk = sw(k)
                out.append(json.dumps([sect, kk, v], sort_keys=True, ensure_ascii=False))
        for f in O["facts"]:
            out.append(json.dumps(["fact", sw(f) if swap else f], sort_keys=True, ensure_ascii=False))
        return sorted(out)
    return canon(False) == canon(True)


def main():
    first = json.load(open(os.path.join(HERE, "results", "first", "summary.json")))
    res, lines = {}, ["| 種別 | 判定できなかった組 | 入れ替えで一致（名前だけが違う） | 一致しない（この手順では判定できない） |", "|---|---|---|---|"]
    for kd, r in first["kinds"].items():
        same, none = [], []
        for a, b in r["timeouts"]:
            (same if swap_equal(a, b) else none).append([a, b])
        res[kd] = {"same": same, "unresolved": none}
        lines.append(f"| {kd} | {len(r['timeouts'])} | {len(same)} | {len(none)} |")
    json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
    open(os.path.join(HERE, "results", "table.md"), "w").write("\n".join(lines))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
