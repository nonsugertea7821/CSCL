#!/usr/bin/env python3
"""turn_origin.py の検査: 合成のトランスクリプト（原文なし）で、出どころの取り出しを確かめる。"""
import json, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).parent
rows = [
    {"type": "user", "turnOrigin": "human", "message": {"content": "x"}},
    {"type": "assistant", "message": {"content": []}},
    {"type": "user", "message": {"content": [{"type": "tool_result"}]}},
    {"type": "assistant", "message": {"content": []}},
    {"type": "user", "turnOrigin": "task_notification", "origin": {"kind": "task-notification"}, "message": {"content": "y"}},
    {"type": "assistant", "message": {"content": []}},
]
bad = []
with tempfile.TemporaryDirectory() as d:
    p = Path(d) / "t.jsonl"
    p.write_text("\n".join(json.dumps(r) for r in rows), encoding="utf-8")
    run = lambda *a: subprocess.run([sys.executable, str(here / "turn_origin.py"), str(p), *a], capture_output=True, text=True).stdout.strip()
    if run("--last") != "org_me org_system":
        bad.append("最後のターンは org_me org_system のはず: " + run("--last"))
    if not run("--all").startswith("ターン 2: org_human 1, org_me 2, org_system 1, org_tool 1"):
        bad.append("--all: " + run("--all"))
    if run("--facts", "mem_turn_9") != "- is: v_refer\n  from: org_me\n  to: mem_turn_9\n- is: v_refer\n  from: org_system\n  to: mem_turn_9":
        bad.append("--facts: " + run("--facts", "mem_turn_9"))
for b in bad:
    print("不合格:", b)
print("合格" if not bad else "")
sys.exit(1 if bad else 0)
