#!/usr/bin/env python3
"""規範（規模に 2 乗して理解に必要な範囲を増やさない）を、毎回読む文に当てる検査（人の指摘 2026-12-19: 保証する仕組みがあるものを、毎回読む文に書くと、必要な読み込み範囲が増える）。
毎回読む文 = CLAUDE.md の全体と、ハートビートの本文（heartbeat_prompt.txt）。
1. 保証の重複: 保証する仕組みがあるのに、毎回読む文の手書きの部分（CLAUDE.md の生成区画の外）に書いてある行を数える。
   保証する仕組み: 毎ターンの参照 = Stop フック（turn_ref.py。Exit Check C4.1）/ 作業後の Exit Check = Stop フック（exit_checks.log）/ 共有状態への書き込みの禁止 = PreToolUse フック（shared_write_guard.py）
2. 規則ごとの保証（rules_guarantee.yaml）: CLAUDE.md の手書き部の規則のうち、(a) 保証する仕組みがある（読まなくてよい。本文を削れる）、(b) 機械で確かめられるのに、保証する仕組みが無い（保証する仕組みを作る課題）、(c) 判断が要り、機械では確かめられない、を数える。
   向きは両方: 1 は消す側（a と重複）、2 は保証に変える側（b）。
3. 手作業の呼び出し（人の指摘 2026-12-19: 保証する仕組みが、私にコマンドの実行を求めるのは、読む範囲を増やし、保証にもならない。仕組みの中で実行する）: 毎回読む文の手書き部と、フックの返す文にある、コマンドを実行させる行を数える。
4. 否定形の規則（人の指摘 2026-12-19: 「〜しない」の規則は、何をするかを言わず、確かめられず、禁止の数が際限なく増える。肯定形に書き直すか、対象が無ければ消す）: 毎回読む文の手書き部の、否定形を含む行を数える（検出は check_limits.py と同じ正規表現）。
5. 大きさ: 毎回読む文の文字数。
使い方: python3 cscl/bootstrap/canon/check_reread.py [作業ツリーの場所] [--list]   重複が 0 件なら終了コード 0"""
import re, sys
from pathlib import Path
import yaml
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "limits"))
from check_limits import NEG_RE

ROOT = Path(next((a for a in sys.argv[1:] if not a.startswith("--")), Path(__file__).resolve().parents[3]))
GUARANTEED = [  # (行に出る語, 保証する仕組み)
    (r"turn_ref\.py", "Stop フック（毎ターンの参照）"),
    (r"Exit Check（`?python3", "Stop フック（作業後の Exit Check）"),
    (r"main への push|force-push|PR のマージ", "PreToolUse フック（共有状態への書き込みの禁止）"),
]


def hand_written(text):
    return re.sub(r"<!-- canon:begin.*?<!-- canon:end -->", "", text, flags=re.S)


def main():
    files = {"CLAUDE.md": hand_written((ROOT / "CLAUDE.md").read_text(encoding="utf-8")),
             "heartbeat_prompt.txt": (ROOT / "cscl/bootstrap/canon/heartbeat_prompt.txt").read_text(encoding="utf-8")}
    dup = []
    for f, t in files.items():
        for i, line in enumerate(t.splitlines(), 1):
            for pat, by in GUARANTEED:
                if re.search(pat, line):
                    dup.append((f, i, by, line.strip()[:70]))
    full = (ROOT / "CLAUDE.md").read_text(encoding="utf-8")
    print(f"毎回読む文: CLAUDE.md {len(full)} 文字（うち生成区画の外 {len(files['CLAUDE.md'])}）、ハートビートの本文 {len(files['heartbeat_prompt.txt'])} 文字")
    print(f"保証の重複: {len(dup)} 行")
    R = yaml.safe_load((Path(__file__).with_name("rules_guarantee.yaml")).read_text(encoding="utf-8"))["rules"]
    hw, bad, a, b, c = files["CLAUDE.md"], [], [], [], []
    for r in R:
        n = hw.count(r["key"])
        if n != 1: bad.append(f"{r['key'][:16]}…（手書き部に {n} 回）")
        if r.get("guard") and not (ROOT / r["guard"]).exists(): bad.append(f"{r['guard']}（保証する仕組みのファイルが無い）")
        (a if r.get("guard") else b if r["kind"] == "mechanical" else c).append(r)
    cmd = re.compile(r"`(python3|git -C|gh api)[^`]*`")
    man = [(f, i, l.strip()[:60]) for f, t in files.items() for i, l in enumerate(t.splitlines(), 1) if cmd.search(l)]
    for h in sorted((ROOT / ".claude/hooks").glob("*.py")):
        man += [(h.name, i, l.strip()[:60]) for i, l in enumerate(h.read_text(encoding="utf-8").splitlines(), 1) if "reason" in l and re.search(r"を実行(して|し、|せよ)|python3 cscl", l)]
    print(f"手作業の呼び出し（コマンドを私に実行させる行。仕組みの中で実行する課題）: {len(man)} 行")
    if "--list" in sys.argv:
        for f, i, l in man: print(f"  {f}:{i}  {l}")
    ng = [(i, l.strip()[:60]) for i, l in enumerate(files["CLAUDE.md"].splitlines(), 1) if NEG_RE.search(l) and not l.lstrip().startswith("|")]
    print(f"否定形を含む行（手書き部）: {len(ng)} 行")
    if "--list" in sys.argv:
        for i, l in ng: print(f"  CLAUDE.md:{i}  {l}")
    print(f"規則 {len(R)} 件: (a) 保証する仕組みがある {len(a)}、(b) 機械で確かめられるのに保証が無い {len(b)}、(c) 判断が要る {len(c)}")
    if "--list" in sys.argv:
        for r in b: print(f"  (b) {r['key'][:24]}…  → {r.get('todo','')}")
    for x in bad: print("  不整合:", x)
    if bad: sys.exit(1)
    if "--list" in sys.argv or dup:
        for f, i, by, l in dup: print(f"  {f}:{i}  [{by}]  {l}")
    sys.exit(1 if dup else 0)


if __name__ == "__main__":
    main()
