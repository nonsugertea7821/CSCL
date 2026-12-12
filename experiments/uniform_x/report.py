#!/usr/bin/env python3
"""results/cells_*.json から、results/tables.md を作る（数と事実だけ。判定はしない）。"""
import json
from pathlib import Path

import x as X
import sources as SRC

HERE = Path(__file__).resolve().parent
RES = HERE / "results"
NAMES = {"P1": "P1 配置", "P2": "P2 制約", "P3": "P3 地位", "P4": "P4 合同", "P5": "P5 法則の型"}


def fmt(x):
    return f"{x:,}"


def case_name(key):
    return "{" + ", ".join(key) + "}"


def main():
    data = {}
    for p in NAMES:
        f = RES / f"cells_{p}.json"
        if f.exists():
            data[p] = json.loads(f.read_text(encoding="utf-8"))
            # σ_W は、最終の規則（F を含む案は、事実の個体化したあとの規則）から数え直す（README 手順の追加の記録 2）
            src = SRC.SOURCES[p]()
            for key, c in data[p]["cells"].items():
                P = X.build(src, set(key))
                c["sigma"]["W"] = len(X.sigma_W(P)); c["sigma"]["W_items"] = X.sigma_W(P)
    out = []
    for p, d in data.items():
        s0 = d["source"]
        out.append(f"### {NAMES[p]}（元の規則 {d['rules0']} 本、世界 {d['worlds']} 個、基の世界の文 {fmt(d['base_sentences'])}、答えの文 {fmt(d['answer_sentences'])}、基の世界と答えが違う世界 {d['worlds_differ_from_world0']}/{d['worlds'] - 1}）")
        out.append("")
        out.append("| 案 | σ_L | σ_S | σ_D | σ_W | σ_F | 照合 | 追加 | 照合の比 | 追加の比 | 同じ世界 | 他の案と同じプログラム |")
        out.append("|---|---|---|---|---|---|---|---|---|---|---|---|")
        sg = s0["sigma"]
        out.append(f"| 元 | {sg['L']} | {sg['S']} | {sg['D']} | {sg['W']} | {fmt(sg['F'])} | {fmt(s0['steps']['scan'])} | {fmt(s0['steps']['add'])} | 1.00 | 1.00 | {s0['same_worlds']}/{d['worlds']} | |")
        for key, c in d["cells"].items():
            sg, st = c["sigma"], c["steps"]
            rs = st["scan"] / s0["steps"]["scan"]
            ra = st["add"] / s0["steps"]["add"]
            share = case_name(c["same_program_as"]) if "same_program_as" in c else ""
            out.append(f"| {case_name(key)} | {sg['L']} | {sg['S']} | {sg['D']} | {sg['W']} | {fmt(sg['F'])} | {fmt(st['scan'])} | {fmt(st['add'])} | {rs:.2f} | {ra:.2f} | {c['same_worlds']}/{c['worlds']} | {share} |")
        out.append("")
    (RES / "tables.md").write_text("\n".join(out), encoding="utf-8")
    print("\n".join(out))


if __name__ == "__main__":
    main()
