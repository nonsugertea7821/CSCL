#!/usr/bin/env python3
"""カノン（目的・規範・記憶）に従うためのフック。受け入れ条件（人の原文）: 「今後全てのターンで目的・規範・記憶を何らかの方法で参照しており、目的と規範に私の知らない変更が無いこと」
  SessionStart（startup / resume / clear / compact）: カノンと記憶のキーの一覧を、文脈に入れる（圧縮のあとの最初のターンも含む）。
  UserPromptSubmit: 毎ターンの最初に、カノンと報告の状態を文脈に入れ、参照を記録する。時刻を、そのターンの始まりとして残す。
  Stop: このターンの参照の記録があるか、目的・規範のカノンに人へ報告していない変更が無いか、このターンで作業ツリーが変わったなら、その版の Exit Check の合格の記録があるかを調べる。満たさなければ、止めずに続けさせる。
"""
import json, os, subprocess, sys, time
from pathlib import Path

ROOT = Path(os.environ.get("CLAUDE_PROJECT_DIR") or Path(__file__).resolve().parents[2])
sys.path.insert(0, str(ROOT / "cscl/bootstrap/canon"))
from tree_hash import tree_hash
TURN_REF = ROOT / "cscl/bootstrap/canon/turn_ref.py"
MEM = Path(os.environ.get("CSCL_MEMORY_DIR") or Path.home() / ".claude/projects/-home-user-CSCL/memory")
STATE, EXITLOG = MEM / "turn_start.json", MEM / "exit_checks.log"


def run(*a):
    return subprocess.run([sys.executable, str(TURN_REF), *a], capture_output=True, text=True, cwd=ROOT)


def record_prompt(text):
    """人の発言を、原文のまま、記憶（archive/MEMORY.md）に追記する（保証: CLAUDE.md の「人は、横から知識と直観を発言として渡す。発言は原文のまま記憶に残し」）。
    システムの通知とハートビートの起動の文は、人の発言でないので、記録しない。"""
    t = text.strip()
    if not t or t.startswith(("[SYSTEM NOTIFICATION", "ハートビート。", "<system-reminder", "<task-notification")):
        return
    f = ROOT / "cscl/library/memory/archive/MEMORY.md"
    try:
        f.parent.mkdir(parents=True, exist_ok=True)
        with f.open("a", encoding="utf-8") as o:
            o.write(f"\n## {time.strftime('%Y-%m-%d %H:%M', time.gmtime())} ユーザーの発言（原文。フックが記録）\n{t}\n")
    except Exception:
        pass


def main():
    try:
        data = json.load(sys.stdin)
    except Exception:
        return 0
    ev, sid = data.get("hook_event_name"), data.get("session_id") or "-"
    if ev == "SessionStart":
        r = run("--session", sid)
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": "【カノンの参照（セッションの開始: " + str(data.get("source")) + "）】\n" + r.stdout}}, ensure_ascii=False))
    elif ev == "UserPromptSubmit":
        STATE.parent.mkdir(parents=True, exist_ok=True)
        try:
            st = json.loads(STATE.read_text()) if STATE.exists() else {}
        except Exception:
            st = {}
        st[sid] = time.time()
        st[sid + "#tree"] = tree_hash(ROOT)   # このターンの始まりの作業ツリー
        STATE.write_text(json.dumps(st))
        record_prompt(data.get("prompt") or "")
        r = run("--brief", "--session", sid)
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "UserPromptSubmit", "additionalContext": "【カノンの参照（このターン）】\n" + r.stdout}}, ensure_ascii=False))
    elif ev == "Stop":
        if data.get("stop_hook_active"):
            return 0
        try:
            since = json.loads(STATE.read_text()).get(sid) if STATE.exists() else None
        except Exception:
            since = None
        r = run("--check", "--session", sid, *(["--since", str(since - 1)] if since else []))
        if r.returncode != 0:
            print(json.dumps({"decision": "block", "reason": "受け入れ条件を満たしていない:\n" + r.stdout + "cscl/bootstrap/canon/turn_ref.py を実行して目的・規範・記憶を参照し、目的・規範のカノンに変更があれば人へ報告してから続ける。"}, ensure_ascii=False))
            return 0
        # このターンで作業ツリーが変わったなら、今の版の Exit Check の合格の記録が要る
        try:
            before = json.loads(STATE.read_text()).get(sid + "#tree") if STATE.exists() else None
        except Exception:
            before = None
        now = tree_hash(ROOT)
        passed = EXITLOG.read_text().split() if EXITLOG.exists() else []
        if before and now not in ("-", before) and f"tree={now}" not in passed:
            print(json.dumps({"decision": "block", "reason": f"このターンで作業ツリーが変わった（{before} → {now}）が、この版の Exit Check の合格の記録が無い。python3 cscl/bootstrap/exit_check/exit_check.py --base origin/main --head . を実行し、FAIL を直して全部合格にしてから続ける（合格すると記録される）。"}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
