#!/usr/bin/env python3
"""ターンの出どころを、トランスクリプトの構造から機械で取り出す（原文は読まない・書かない）。
出どころ = 記憶の個体 org_human（人）・org_me（私）・org_system（システム）・org_tool（ツール）。種類は syntax.referrer（述べるもの）。
  ターンの先頭の user 行の turnOrigin: human → org_human、task_notification / system → org_system。
  そのターンに tool_result の行がある → org_tool。assistant の行がある → org_me。
事実の形: {is: v_refer, from: org_*, to: <そのターンの記録>}（出どころが、そのターンの記録を述べる）。
  turn_origin.py TRANSCRIPT --last           最後のターンの出どころ（org_* の一覧）
  turn_origin.py TRANSCRIPT --all            全ターンの出どころの数（org_* ごとのターン数）
  turn_origin.py TRANSCRIPT --facts KEY      最後のターンの出どころを、記録 KEY への v_refer の事実（YAML）として出す
"""
import json, sys

HEAD = {"human": "org_human", "task_notification": "org_system", "system": "org_system"}


def turns(path):
    """トランスクリプトを、ターンごとの出どころの集合に分ける。ターンの境目 = turnOrigin を持つ user 行。"""
    out, cur = [], None
    for line in open(path, encoding="utf-8"):
        try:
            d = json.loads(line)
        except Exception:
            continue
        t = d.get("type")
        if t == "user" and d.get("turnOrigin"):
            cur = {HEAD.get(d["turnOrigin"], "org_system")}
            out.append(cur)
        elif cur is None:
            continue
        elif t == "user" and isinstance(d.get("message", {}).get("content"), list) and any(isinstance(x, dict) and x.get("type") == "tool_result" for x in d["message"]["content"]):
            cur.add("org_tool")
        elif t == "assistant":
            cur.add("org_me")
    return out


def order(s):
    return [k for k in ("org_human", "org_me", "org_system", "org_tool") if k in s]


def main():
    ts = turns(sys.argv[1])
    if "--all" in sys.argv:
        n = {}
        for s in ts:
            for k in s:
                n[k] = n.get(k, 0) + 1
        print(f"ターン {len(ts)}:", ", ".join(f"{k} {n.get(k, 0)}" for k in ("org_human", "org_me", "org_system", "org_tool")))
    elif "--facts" in sys.argv and ts:
        key = sys.argv[sys.argv.index("--facts") + 1]
        print("\n".join(f"- is: v_refer\n  from: {o}\n  to: {key}" for o in order(ts[-1])))
    elif ts:
        print(" ".join(order(ts[-1])))
    return 0


if __name__ == "__main__":
    sys.exit(main())
