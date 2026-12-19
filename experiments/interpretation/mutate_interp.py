#!/usr/bin/env python3
"""解釈の定義の変異検査。ja_dict.yaml の写しを変えて検査器を走らせ、元に戻す（git の操作はしない）。"""
import copy, json, subprocess, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
P = ROOT / "cscl/library/ja_dict/ja_dict.yaml"
good = yaml.safe_load(open(P, encoding="utf-8"))


def run(d):
    yaml.safe_dump(d, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    r = subprocess.run([sys.executable, str(ROOT / "cscl/bootstrap/type_checker/type_checker.py")], capture_output=True, text=True, cwd=ROOT)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode, [l[:130] for l in out[:3]]


refs = [f for f in good["facts"] if f.get("is") == "v_refer"]
w_a, x_a = refs[0]["from"], refs[0]["to"]; w_b, x_b = refs[1]["from"], refs[1]["to"]


def poly():      # 1 つの語が、観測で別の 2 つの概念を指す
    d = copy.deepcopy(good); d["facts"].append({"is": "v_refer", "from": w_a, "to": x_b}); return d
def synonym():   # 観測で同じ 1 つの概念を、2 つの語が指す
    d = copy.deepcopy(good); d["individuals"]["w_new"] = {"is": "word", "val": {"text": "別名"}}; d["facts"].append({"is": "v_refer", "from": "w_new", "to": x_a}); return d
def unnamed():   # 概念を指す文を 1 つ消す
    d = copy.deepcopy(good); d["facts"] = [f for f in d["facts"] if not (f.get("is") == "v_refer" and f.get("to") == x_a)]; return d
def dangling():  # 存在しない概念を指す
    d = copy.deepcopy(good); d["facts"].append({"is": "v_refer", "from": w_a, "to": "std.no_such_node"}); return d


CASES = [("M0", "変異なし", lambda: copy.deepcopy(good)), ("M1", "多義: 1 つの語が別の 2 つの概念を指す", poly), ("M2", "同義: 同じ概念を 2 つの語が指す", synonym),
         ("M3", "全域の違反: 名づけられていない概念", unnamed), ("M4", "存在しない概念を指す文", dangling)]
res = {}
try:
    for k, desc, f in CASES:
        code, head = run(f())
        res[k] = {"内容": desc, "終了コード": code, "出力の先頭": head}
        print(k, desc, "→", "FAIL（検出）" if code else "PASS（通過）", head[1][:120] if len(head) > 1 else head[0][:80])
finally:
    yaml.safe_dump(good, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
json.dump(res, open(Path(__file__).parent / "results/mutation.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
