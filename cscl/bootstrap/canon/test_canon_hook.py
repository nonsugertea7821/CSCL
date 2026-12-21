#!/usr/bin/env python3
"""カノンに従うフックの検査。作業ツリーの写しと、空の状態の置き場で、フックに事象を送り、受け入れ条件の通り・落ちを確かめる。
使い方: python3 cscl/bootstrap/canon/test_canon_hook.py   （リポジトリの根から。終了コード 0 = 全部合格）"""
import json, os, shutil, subprocess, sys, tempfile
import yaml
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
T = Path(tempfile.mkdtemp())
(T / "proj/cscl/bootstrap/exit_check").mkdir(parents=True, exist_ok=True)
LIB = [f"cscl/{'toolchain' if x in ('norm', 'memory', 'obsk') else 'library'}/{x}/{x}.yaml" for x in ("syntax", "interp", "exec", "norm", "memory", "obsk")]
for rel in ["cscl/bootstrap/canon/turn_ref.py", "cscl/bootstrap/canon/tree_hash.py", "cscl/bootstrap/canon/turn_origin.py", "experiments/acceptance_def/explain_all.py", ".claude/hooks/canon_hook.py", ".claude/hooks/shared_write_guard.py"] + LIB:
    (T / "proj" / rel).parent.mkdir(parents=True, exist_ok=True)
    shutil.copy(ROOT / rel, T / "proj" / rel)
subprocess.run(["git", "init", "-q"], cwd=T / "proj", capture_output=True)
ENV = {**os.environ, "CSCL_MEMORY_DIR": str(T / "mem"), "CLAUDE_PROJECT_DIR": str(T / "proj")}
HOOK, TURN_REF, MEM = T / "proj/.claude/hooks/canon_hook.py", T / "proj/cscl/bootstrap/canon/turn_ref.py", T / "proj/cscl/toolchain/memory/memory.yaml"


def fire(ev, sid, **kw):
    r = subprocess.run([sys.executable, str(HOOK)], input=json.dumps({"hook_event_name": ev, "session_id": sid, **kw}), capture_output=True, text=True, env=ENV)
    return json.loads(r.stdout) if r.stdout.strip() else None


bad = []
def case(name, ok): print(("合格 " if ok else "不合格 ") + name); (None if ok else bad.append(name))

o = fire("SessionStart", "a", source="compact")
case("SessionStart（compact）で、カノンとキーの一覧が文脈に入る", bool(o) and "mem_q_obj" in o["hookSpecificOutput"]["additionalContext"] and "記憶のキー" in o["hookSpecificOutput"]["additionalContext"])
o = fire("Stop", "b")
case("このターンの参照がなくても、Stop が参照を記録して通す（私に実行を求めない）", o is None)
fire("UserPromptSubmit", "b")
case("UserPromptSubmit のあとなら、Stop が通る", fire("Stop", "b") is None)
subprocess.run([sys.executable, str(TURN_REF), "--ack", "検査"], env=ENV, capture_output=True)
case("報告した版と同じカノンなら、Stop が通る", fire("UserPromptSubmit", "b") and fire("Stop", "b") is None)
LAW = T / "proj/cscl/library/interp/interp.yaml"   # 目的の定義（解釈の層）から、求める文を 1 つ消す
Y = yaml.safe_load(LAW.read_text(encoding="utf-8"))
Y["facts"] = [f for f in Y["facts"] if not (str(f.get("is", "")).split(".")[-1] == "v_require" and f.get("from") == "int_total")]
LAW.write_text(yaml.safe_dump(Y, allow_unicode=True, sort_keys=False), encoding="utf-8")
fire("UserPromptSubmit", "b")
o = fire("Stop", "b")
case("報告のあと、目的の定義（法則）を書き換えると、Stop が止める", bool(o) and o["decision"] == "block" and "報告していない変更" in o["reason"])
case("stop_hook_active のときは、止めない（繰り返しを避ける）", fire("Stop", "b", stop_hook_active=True) is None)
subprocess.run([sys.executable, str(TURN_REF), "--ack", "検査（定義の書き換えを報告した）"], env=ENV, capture_output=True)
# 作業ツリーが変わったターンは、Stop が Exit Check を実行する（私に実行を求めない）。FAIL の行だけを返し、合格なら記録して通す
EC = T / "proj/cscl/bootstrap/exit_check/exit_check.py"
STUB = """import os, subprocess, sys
head = sys.argv[sys.argv.index("--head") + 1]
if os.environ.get("EC_FAIL"):
    print("| C9.9 | 見本の検査 | FAIL | 見本の詳細 |"); sys.exit(1)
th = subprocess.run([sys.executable, os.path.join(head, "cscl/bootstrap/canon/tree_hash.py"), head], capture_output=True, text=True).stdout.strip()
open(os.path.join(os.environ["CSCL_MEMORY_DIR"], "exit_checks.log"), "a").write(f"time=1 tree={th}\\n"); print("| C0.0 | 見本 | 合格 |")
"""
EC.write_text(STUB)
(T / "proj/cscl/x.txt").write_text("a")
fire("UserPromptSubmit", "c")
(T / "proj/cscl/x.txt").write_text("b")   # このターンで作業ツリーが変わった
ENV["EC_FAIL"] = "1"
o = fire("Stop", "c")
case("作業ツリーが変わり、Exit Check が FAIL なら、Stop が FAIL の行だけを返して止める", bool(o) and o["decision"] == "block" and "C9.9" in o["reason"] and "C0.0" not in o["reason"])
del ENV["EC_FAIL"]
case("Exit Check が合格なら、Stop が通り、その版が記録される", fire("Stop", "c") is None and "tree=" in (T / "mem/exit_checks.log").read_text())
(T / "proj/cscl/toolchain/memory/archive").mkdir(parents=True, exist_ok=True)
fire("UserPromptSubmit", "d"); (T / "proj/cscl/toolchain/memory/archive/MEMORY.md").write_text("追記")
case("記憶の追記ファイル（archive/）だけが変わったターンは、Exit Check を実行しない", fire("Stop", "d") is None)
# 人の発言は、原文のまま記録しない（公開リポジトリに入るため）
fire("UserPromptSubmit", "e", prompt="これは人の発言です。残してはならない。")
mf = T / "proj/cscl/toolchain/memory/archive/MEMORY.md"
case("人の発言を、原文のまま、リポジトリの中に書かない", not mf.exists() or "これは人の発言です" not in mf.read_text(encoding="utf-8"))
# 人の発言のターンで、記憶（memory.yaml）が変わっていなければ、Stop が止める（1 回だけ）。人以外の出どころのターンは止めない
def transcript(origin):
    f = T / f"t_{origin}.jsonl"
    f.write_text("\n".join(json.dumps(r) for r in [{"type": "user", "turnOrigin": origin, "message": {"content": "x"}}, {"type": "assistant", "message": {"content": []}}]), encoding="utf-8")
    return str(f)
fire("UserPromptSubmit", "f")
o = fire("Stop", "f", transcript_path=transcript("human"))
case("人の発言のターンで、記憶が変わっていなければ、Stop が止める", bool(o) and o["decision"] == "block" and "解釈の記録" in o["reason"])
case("stop_hook_active のときは、人の発言のターンでも止めない", fire("Stop", "f", transcript_path=transcript("human"), stop_hook_active=True) is None)
fire("UserPromptSubmit", "g")
MEM.write_text(MEM.read_text(encoding="utf-8") + "\n# 記録を足した\n", encoding="utf-8")
case("人の発言のターンで、記憶が変わっていれば、Stop が通る", fire("Stop", "g", transcript_path=transcript("human")) is None)
fire("UserPromptSubmit", "h")
case("システムの通知のターンは、記憶が変わっていなくても、Stop が通る", fire("Stop", "h", transcript_path=transcript("task_notification")) is None)
# 共有状態への書き込みは、PreToolUse が止める
def guard(cmd):
    r = subprocess.run([sys.executable, str(T / "proj/.claude/hooks/shared_write_guard.py")], input=json.dumps({"tool_input": {"command": cmd}}), capture_output=True, text=True, env=ENV)
    return bool(r.stdout.strip()) and json.loads(r.stdout)["hookSpecificOutput"]["permissionDecision"] == "deny"
for c in ("git push origin main", "git push -u origin HEAD:main", "git push --force origin impl/canon", "git push -f", "gh pr merge 292", "gh pr ready 292", "gh api -X PUT repos/o/r/pulls/1/merge", "gh api repos/o/r/pulls/1/ccr/auto_merge -X PUT"):
    case(f"止める: {c}", guard(c))
for c in ("git push -u origin impl/canon", "git push origin exp/x", "gh api repos/o/r/issues -f title=t", "git log main..HEAD"):
    case(f"通す: {c}", not guard(c))
(T / "proj/.claude/shared_write_released").write_text("")
case("人が .claude/shared_write_released を置くと、止めない", not guard("git push origin main"))
shutil.rmtree(T, ignore_errors=True)
sys.exit(1 if bad else 0)
