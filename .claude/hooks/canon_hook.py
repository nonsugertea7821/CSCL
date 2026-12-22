#!/usr/bin/env python3
"""カノン（目的・規範・記憶）に従うためのフック。受け入れ条件（人の原文）: 「今後全てのターンで目的・規範・記憶を何らかの方法で参照しており、目的と規範に私の知らない変更が無いこと」
  SessionStart（startup / resume / clear / compact）: カノンと記憶のキーの一覧を、文脈に入れる（圧縮のあとの最初のターンも含む）。
  UserPromptSubmit: 毎ターンの最初に、カノンと報告の状態を文脈に入れ、参照を記録する。時刻を、そのターンの始まりとして残す。
  Stop: このターンの参照の記録があるか、目的・規範のカノンに人へ報告していない変更が無いか、このターンで作業ツリーが変わったなら、その版の Exit Check の合格の記録が無ければ、Exit Check を実行し（所要は数分）、FAIL があれば止める。
"""
import json, os, subprocess, sys, time
from pathlib import Path

ROOT = Path(os.environ.get("CLAUDE_PROJECT_DIR") or Path(__file__).resolve().parents[2])
sys.path.insert(0, str(ROOT / "cscl/bootstrap/canon"))
from tree_hash import tree_hash
import hashlib
from turn_origin import turns as origin_turns
TURN_REF = ROOT / "cscl/bootstrap/canon/turn_ref.py"
MEM = Path(os.environ.get("CSCL_MEMORY_DIR") or Path.home() / ".claude/projects/-home-user-CSCL/memory")
STATE, EXITLOG = MEM / "turn_start.json", MEM / "exit_checks.log"


def mem_hash():
    f = ROOT / "cscl/toolchain/memory/memory.yaml"
    return hashlib.sha256(f.read_bytes()).hexdigest()[:12] if f.exists() else "-"


def run(*a):
    return subprocess.run([sys.executable, str(TURN_REF), *a], capture_output=True, text=True, cwd=ROOT)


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
        st[sid + "#mem"] = mem_hash()         # このターンの始まりの記憶（人の発言のターンで、記憶に書かれたかを Stop で確かめる）
        STATE.write_text(json.dumps(st))
        r = run("--brief", "--session", sid)
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "UserPromptSubmit", "additionalContext": "【カノンの参照（このターン）】\n" + r.stdout}}, ensure_ascii=False))
    elif ev == "Stop":
        if data.get("stop_hook_active"):
            return 0
        try:
            since = json.loads(STATE.read_text()).get(sid) if STATE.exists() else None
        except Exception:
            since = None
        chk = lambda: run("--check", "--session", sid, *(["--since", str(since - 1)] if since else []))
        r = chk()
        if r.returncode != 0:
            run("--brief", "--session", sid)   # このターンの参照が無ければ、保証する側が参照を記録する（私に実行を求めない）
            r = chk()
        if r.returncode != 0:
            print(json.dumps({"decision": "block", "reason": "受け入れ条件を満たしていない:\n" + r.stdout + "目的・規範のカノンに、人へ報告していない変更がある。人へ報告して合意を得てから続ける。"}, ensure_ascii=False))
            return 0
        # 人の発言のターンで、記憶（memory.yaml）が変わっていなければ、解釈を書くよう止める（原文は書かない）。止めるのは 1 回だけ（上の stop_hook_active）
        try:
            mem0 = json.loads(STATE.read_text()).get(sid + "#mem") if STATE.exists() else None
            tp = data.get("transcript_path")
            human = bool(tp) and "org_human" in (origin_turns(tp)[-1] if origin_turns(tp) else set())
        except Exception:
            mem0, human = None, False
        if human and mem0 and mem0 == mem_hash():
            print(json.dumps({"decision": "block", "reason": "このターンは人の発言から始まったが、記憶（cscl/toolchain/memory/memory.yaml）に、解釈の記録が足されていない。人の発言の解釈（概念の識別子の参照）か、判断・測定・残った作業を、記録として足す（experiments/memory_domain/records.py → build_memory.py）。出どころの事実は `python3 cscl/bootstrap/canon/turn_origin.py <transcript> --facts KEY` で出せる。原文は書かない。"}, ensure_ascii=False))
            return 0
        # このターンで作業ツリーが変わったなら、今の版の Exit Check の合格の記録が要る
        try:
            before = json.loads(STATE.read_text()).get(sid + "#tree") if STATE.exists() else None
        except Exception:
            before = None
        now = tree_hash(ROOT)
        passed = EXITLOG.read_text().split() if EXITLOG.exists() else []
        if before and now not in ("-", before) and f"tree={now}" not in passed:
            ec = ROOT / "cscl/bootstrap/exit_check/exit_check.py"
            if not ec.exists():
                return 0
            # 保証する側が、Exit Check を実行する（私に実行を求めない）。合格すれば記録され、FAIL の行だけを返す
            try:
                x = subprocess.run([sys.executable, str(ec), "--base", "origin/main", "--head", str(ROOT)], capture_output=True, text=True, cwd=ROOT, timeout=840)
            except subprocess.TimeoutExpired:
                x = None
            if x is None or x.returncode != 0:
                fails = [l.strip()[:200] for l in (x.stdout.splitlines() if x else []) if "| FAIL |" in l]
                print(json.dumps({"decision": "block", "reason": f"このターンで作業ツリーが変わった（{before} → {now}）。Exit Check を実行した結果、" + ("時間切れ（840 秒）。" if x is None else "FAIL がある:\n" + "\n".join(fails) + "\nFAIL を直して続ける（Exit Check は、次の終わりにまた実行される）。")}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
