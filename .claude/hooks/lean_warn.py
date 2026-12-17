#!/usr/bin/env python3
"""PostToolUse フック: 書いた・直した Lean ファイルの定理がすべて同じ形のとき、警告を 1 行出す（検出のみ）。"""
import json, os, re, sys, time

MSG = "警告: 作業の回避の疑い。実行して解消すること。"
STMT = re.compile(r"^\s*(?:theorem|lemma|example)\b(.*?):=", re.S | re.M)
QUANT = re.compile(r"∀|∃|→|↔|\bforall\b|\bexists\b|⊢")
COUNT = re.compile(r"(length|card|count|size|\.all\b|contains)")
LIT = re.compile(r"=\s*(\d+|true)\s*$")


def strip(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def flagged(path):
    try:
        text = strip(open(path, encoding="utf-8").read())
    except OSError:
        return False
    stmts = [m.group(1).strip() for m in STMT.finditer(text)]
    if not stmts:
        return False
    for s in stmts:
        body = s.split(":", 1)[-1] if ":" in s else s
        if QUANT.search(body) or not COUNT.search(body) or not LIT.search(body.strip()):
            return False
    return True


def candidates(data):
    ti = data.get("tool_input", {}) or {}
    out = []
    fp = ti.get("file_path")
    if fp:
        out.append(fp)
    cmd = ti.get("command")
    if cmd:
        dirs = [data.get("cwd") or os.getcwd()] + re.findall(r"cd\s+(\S+)", cmd)
        for tok in re.findall(r"[\w./~-]+\.lean\b", cmd):
            for d in dirs:
                out.append(tok if os.path.isabs(tok) else os.path.join(d, tok))
    fresh = lambda p: fp == p or time.time() - os.path.getmtime(p) < 300
    return [p for p in out if p.endswith(".lean") and os.path.exists(p) and fresh(p)]


def main():
    try:
        data = json.load(sys.stdin)
    except Exception:
        return 0
    if any(flagged(p) for p in candidates(data)):
        print(json.dumps({"systemMessage": MSG, "hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": MSG}}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
