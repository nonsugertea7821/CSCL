#!/usr/bin/env python3
"""記憶ドメインの変異検査。memory.yaml の写しを変えて検査器を走らせ、元に戻す（git の操作はしない）。
使い方: python3 mutate_memory.py   （リポジトリの根から。出力: results/mutation.json）"""
import copy, json, subprocess, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
P = ROOT / "cscl/library/memory/memory.yaml"
good = yaml.safe_load(open(P, encoding="utf-8"))


def run(d):
    yaml.safe_dump(d, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    r = subprocess.run([sys.executable, str(ROOT / "cscl/bootstrap/type_checker/type_checker.py")], capture_output=True, text=True, cwd=ROOT)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode, [l[:120] for l in out[:3]]


def m_drop_ref():
    d = copy.deepcopy(good); d["facts"] = [f for f in d["facts"] if not (f.get("from") == "mem_d_mem" and f.get("to") == "mem_r_obj")]; return d
def m_orphan_decision():
    d = copy.deepcopy(good); d["individuals"]["mem_d_new"] = {"is": "m_decision"}; return d
def m_unknown_kind():
    d = copy.deepcopy(good); d["individuals"]["mem_x_new"] = {"is": "m_nokind"}; d["facts"].append({"is": "v_refer", "from": "mem_x_new", "to": "norm"}); return d
def m_with_display():
    d = copy.deepcopy(good); d["individuals"]["mem_q_disp"] = {"is": "m_open", "display": "表示語を持つ記録"}; d["facts"].append({"is": "v_refer", "from": "mem_q_disp", "to": "norm"}); return d
def m_dangling():
    d = copy.deepcopy(good); d["facts"].append({"is": "v_refer", "from": "mem_q_root", "to": "mem_nowhere"}); return d
def m_with_text():
    d = copy.deepcopy(good); d["individuals"]["mem_q_txt"] = {"is": "m_open", "val": {"text": "x"}}; d["facts"].append({"is": "v_refer", "from": "mem_q_txt", "to": "norm"}); return d
def m_two_kinds():
    d = copy.deepcopy(good); d["individuals"]["mem_q_two"] = {"is": ["m_open", "m_interp"]}; d["facts"].append({"is": "v_refer", "from": "mem_q_two", "to": "norm"}); return d


CASES = [("M0", "変異なし", lambda: copy.deepcopy(good)), ("M1", "決定から根へ着く参照を消す", m_drop_ref), ("M2", "参照のない決定を足す", m_orphan_decision),
         ("M3", "存在しない種類の記録", m_unknown_kind), ("M4", "記録に表示語を持たせる", m_with_display), ("M5", "存在しない記録への参照", m_dangling),
         ("M6", "記録に本文を持たせる", m_with_text), ("M7", "種類を 2 つ持つ記録", m_two_kinds)]
res = {}
try:
    for k, desc, f in CASES:
        code, head = run(f())
        res[k] = {"内容": desc, "検査の終了コード": code, "出力の先頭": head}
        print(k, desc, "→", "FAIL（検出）" if code else "PASS（通過）", head[1][:100] if len(head) > 1 else "")
finally:
    yaml.safe_dump(good, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
(Path(__file__).parent / "results").mkdir(exist_ok=True)
json.dump(res, open(Path(__file__).parent / "results/mutation.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
