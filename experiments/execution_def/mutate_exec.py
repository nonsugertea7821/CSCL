#!/usr/bin/env python3
"""実行の定義の変異検査。exec_world.yaml の写しを変えて検査器を走らせ、元に戻す（git の操作はしない）。"""
import copy, json, subprocess, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
P = ROOT / "cscl/library/exec_world/exec_world.yaml"
good = yaml.safe_load(open(P, encoding="utf-8"))


def run(d):
    yaml.safe_dump(d, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    r = subprocess.run([sys.executable, str(ROOT / "cscl/bootstrap/type_checker/type_checker.py")], capture_output=True, text=True, cwd=ROOT)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode, [l[:140] for l in out[:3]]


F = lambda v, a, b: {"is": f"exec.v_x_{v}", "from": f"xw_{a}", "to": f"xw_{b}"}


def add_step(d, t, s_from, s_to, o, new_state=True):
    d["individuals"][f"xw_{t}"] = {"is": "run", "display": f"歩み {t}"}
    if new_state: d["individuals"][f"xw_{s_to}"] = {"is": "state", "display": f"状態 {s_to}"}
    d["facts"] += [F("before", t, s_from), F("after", t, s_to), F("by", t, o)]


def branching():   # 同じ状態から出る歩みが 2 つ（選び方が記録に 1 つに決まっていない）
    d = copy.deepcopy(good); add_step(d, "t3", "s0", "s3", "o1"); return d
def unmet_pre():   # 前提の文が成り立たない状態で規則を使う
    d = copy.deepcopy(good); add_step(d, "t3", "s2", "s3", "o1"); return d
def lost_frame():  # 取り除かれた文が、後の状態で成り立つべきだと述べる
    d = copy.deepcopy(good); d["facts"].append(F("want", "s2", "p")); return d
def not_function():  # 1 つの歩みが、後の状態を 2 つ持つ
    d = copy.deepcopy(good); d["facts"].append(F("after", "t1", "s2")); return d
def broken_frame():  # 最初の状態に s が無い（frame で残る文が無い）
    d = copy.deepcopy(good); d["facts"] = [f for f in d["facts"] if not (f["is"].endswith("v_x_in") and f["to"] == "xw_s")]; return d


CASES = [("M0", "変異なし", lambda: copy.deepcopy(good)), ("M1", "同じ状態から出る歩みが 2 つ", branching), ("M2", "前提が成り立たない状態で規則を使う", unmet_pre),
         ("M3", "取り除かれた文が成り立つべきだと述べる", lost_frame), ("M4", "1 つの歩みが後の状態を 2 つ持つ", not_function), ("M5", "最初の状態に文が無い", broken_frame)]
res = {}
try:
    for k, desc, f in CASES:
        code, head = run(f())
        res[k] = {"内容": desc, "終了コード": code, "出力の先頭": head}
        print(k, desc, "→", "FAIL（検出）" if code else "PASS（通過）", head[1][:130] if len(head) > 1 else head[0][:70])
finally:
    yaml.safe_dump(good, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
json.dump(res, open(Path(__file__).parent / "results/mutation.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
