#!/usr/bin/env python3
"""共有状態への書き込みを止める PreToolUse フック（Bash）。人が外すまで、次を止める: main/master への push、force-push、PR のマージ・ready-for-review・auto_merge、リモートの削除。
外すのは人: リポジトリに `.claude/shared_write_released` を置く（置かれている間、止めない）。
コマンドの判定は正規表現による近似（シェルの変数や関数を通した書き方は見抜けない）。"""
import json, os, re, sys
from pathlib import Path

ROOT = Path(os.environ.get("CLAUDE_PROJECT_DIR") or Path(__file__).resolve().parents[2])
RULES = [
    (r"\bgit\s+push\b[^|;&]*(\s(main|master)\b|:(main|master)\b|\bHEAD:(refs/heads/)?(main|master)\b)", "main/master への push"),
    (r"\bgit\s+push\b[^|;&]*(\s--force\b|\s--force-with-lease\b|\s-f\b|\s\+[\w/.-]+)", "force-push"),
    (r"\bgit\s+push\b[^|;&]*\s--delete\b|\bgit\s+push\s+\S+\s+:[\w/.-]+", "リモートのブランチの削除"),
    (r"\bgh\s+pr\s+(merge|ready)\b", "PR のマージ、または ready-for-review"),
    (r"\bgh\s+api\b[^|;&]*(ready_for_review|auto_merge|/merge\b)", "PR のマージ、ready-for-review、auto_merge（gh api）"),
    (r"\bgh\s+api\b[^|;&]*(-X|--method)\s+DELETE\b", "gh api の DELETE"),
]


def main():
    try:
        d = json.load(sys.stdin)
    except Exception:
        return 0
    cmd = (d.get("tool_input") or {}).get("command") or ""
    if (ROOT / ".claude/shared_write_released").exists():
        return 0
    for pat, what in RULES:
        if re.search(pat, cmd):
            print(json.dumps({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                  "permissionDecisionReason": f"共有状態への書き込み（{what}）は、人が制約を外すまで行わない。外すのは人（.claude/shared_write_released を置く）。ブランチ（exp/・impl/）への push、issue、draft PR は行ってよい。"}}, ensure_ascii=False))
            return 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
