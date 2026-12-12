#!/usr/bin/env python3
"""PostToolUse フック: 書いた・直した ADR（docs/adr/*.md）に、否定形で終わる文があれば、警告を出す（docs/adr/README.md の取り決め）。"""
import json, os, re, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "cscl", "bootstrap", "limits"))
from check_adr_negation import check_text  # noqa: E402


def candidates(data):
    ti = data.get("tool_input", {}) or {}
    out, fp = [], ti.get("file_path")
    if fp:
        out.append(fp)
    cmd = ti.get("command")
    if cmd:
        dirs = [data.get("cwd") or os.getcwd()] + re.findall(r"cd\s+(\S+)", cmd)
        for tok in re.findall(r"[\w./~一-龥ぁ-んァ-ン-]*docs/adr/[\w./一-龥ぁ-んァ-ン-]+\.md", cmd):
            for d in dirs:
                out.append(tok if os.path.isabs(tok) else os.path.join(d, tok))
    fresh = lambda p: fp == p or time.time() - os.path.getmtime(p) < 300
    return [p for p in out if "/docs/adr/" in p and p.endswith(".md") and not p.endswith("README.md") and os.path.exists(p) and fresh(p)]


def main():
    try:
        data = json.load(sys.stdin)
    except Exception:
        return 0
    msgs = []
    for p in candidates(data):
        hits = check_text(open(p, encoding="utf-8").read())
        if hits:
            msgs.append(f"警告: {os.path.basename(p)} に、否定形で終わる文が {len(hits)} 件ある（行 {', '.join(str(i) for i, _ in hits[:8])}）。肯定の形に書き直すこと。")
    if msgs:
        m = " ".join(msgs)
        print(json.dumps({"systemMessage": m, "hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": m}}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
