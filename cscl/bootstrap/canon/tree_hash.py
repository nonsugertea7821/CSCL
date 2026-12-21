#!/usr/bin/env python3
"""作業ツリーのうち、言語・検査・フックに関わる部分（cscl/、experiments/、.claude/、.github/、CLAUDE.md。記憶の追記ファイル archive/ を除く）の内容のハッシュ。
Exit Check が合格した版の記録（exit_checks.log）と、Stop フックの、このターンで作業ツリーが変わったかの判定に使う。
使い方: python3 cscl/bootstrap/canon/tree_hash.py [作業ツリーの場所]    ハッシュ（12 文字）を標準出力へ。git が使えなければ "-"。"""
import os, subprocess, sys, tempfile
from pathlib import Path

PATHS = ["cscl", "experiments", ".claude", ".github", "CLAUDE.md", ":(exclude)cscl/toolchain/memory/archive"]


def tree_hash(root):
    root = str(root)
    with tempfile.TemporaryDirectory() as t:
        env = {**os.environ, "GIT_INDEX_FILE": os.path.join(t, "index")}
        try:
            subprocess.run(["git", "add", "-A", "--", *[x for x in PATHS if x.startswith(":") or os.path.exists(os.path.join(root, x))]], cwd=root, env=env, capture_output=True, check=True)
            return subprocess.run(["git", "write-tree"], cwd=root, env=env, capture_output=True, text=True, check=True).stdout.strip()[:12]
        except Exception:
            return "-"


if __name__ == "__main__":
    print(tree_hash(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[3]))
