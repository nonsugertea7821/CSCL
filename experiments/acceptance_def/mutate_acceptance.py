#!/usr/bin/env python3
"""受け入れ条件の変異検査。memory.yaml の写しを変えて検査器を走らせ、元に戻す（git の操作はしない）。
時間を縮めるため、実行の間だけ cscl.yaml から norm 層を外す（受け入れ条件の法則は norm 層を読まない）。
使い方: python3 experiments/acceptance_def/mutate_acceptance.py   （リポジトリの根から。出力: results/mutation.json）"""
import copy, json, subprocess, sys
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
P, C = ROOT / "cscl/library/memory/memory.yaml", ROOT / "cscl.yaml"
good, cfg0 = yaml.safe_load(open(P, encoding="utf-8")), open(C, encoding="utf-8").read()
cfg = yaml.safe_load(cfg0); cfg["library"] = [x for x in cfg["library"] if "norm" not in x]
CANON = ["mem_q_obj", "mem_q_norm", "mem_k_index"]


def run(d):
    yaml.safe_dump(d, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    r = subprocess.run([sys.executable, str(ROOT / "cscl/bootstrap/type_checker/type_checker.py")], capture_output=True, text=True, cwd=ROOT)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode, [l[:140] for l in out[:3]]


def drop(frm, to):
    d = copy.deepcopy(good); d["facts"] = [f for f in d["facts"] if not (f.get("from") == frm and f.get("to") == to)]; return d
def with_report(text_of_report=None):
    d = copy.deepcopy(good)
    d["individuals"]["mem_rep_1"] = {"is": "m_report", "display": "報告 1", "val": {"text": text_of_report or good["individuals"]["mem_q_obj"]["val"]["text"]}}
    d["facts"].append({"is": "v_refer", "from": "mem_rep_1", "to": "mem_q_obj"}); return d
def m_edit_after_report():
    d = with_report(); d["individuals"]["mem_q_obj"]["val"]["text"] += "（変更）"; return d
def m_new_turn_no_refs():
    d = copy.deepcopy(good); d["individuals"]["mem_turn_9"] = {"is": "m_turn", "display": "参照のないターン", "val": {"text": "x"}}; return d
def m_turn_refs_noncanon():
    d = drop("mem_turn_1", "mem_q_obj"); d["facts"].append({"is": "v_refer", "from": "mem_turn_1", "to": "mem_q_adr"}); return d
def m_indirect():
    d = drop("mem_turn_1", "mem_q_obj"); d["facts"].append({"is": "v_refer", "from": "mem_turn_1", "to": "mem_r_obj"}); return d


CASES = [("M0", "変異なし（見本のターン 3、報告なし）", lambda: copy.deepcopy(good), "通る"),
         ("M1", "ターンから目的のカノンへの参照を消す", lambda: drop("mem_turn_1", "mem_q_obj"), "落ちる"),
         ("M2", "ターンから記憶のカノンへの参照を消す", lambda: drop("mem_turn_2", "mem_k_index"), "落ちる"),
         ("M3", "参照のないターンを足す", m_new_turn_no_refs, "落ちる"),
         ("M4", "ターンの参照先を、カノンでない記録にする", m_turn_refs_noncanon, "落ちる"),
         ("M5", "ターンが、カノンを参照する記録を経由して届く（私の復元 mem_r_obj は目的のカノンを参照する）", m_indirect, "通る"),
         ("M6", "報告を足す（本文はカノンと同じ）", lambda: with_report(), "通る"),
         ("M7", "報告のあと、カノンの本文を書き換える", m_edit_after_report, "落ちる")]
res = {}
try:
    yaml.safe_dump(cfg, open(C, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
    for k, desc, f, want in CASES:
        code, head = run(f())
        got = "落ちる" if code else "通る"
        res[k] = {"内容": desc, "期待": want, "結果": got, "出力の先頭": head}
        print(k, desc, "→", got, "（期待どおり）" if got == want else "（期待と違う）", head[1][:110] if len(head) > 1 else "")
finally:
    yaml.safe_dump(good, open(P, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
    open(C, "w", encoding="utf-8").write(cfg0)
(Path(__file__).parent / "results").mkdir(exist_ok=True)
json.dump(res, open(Path(__file__).parent / "results/mutation.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
