"""実験H 手順2: world.json から、前提に否定・個数の限定を持つ規則の導く文を空にした world_pos.json を作る。
使い方: python export_pos.py <world.json> <出力の world_pos.json>"""
import json
import sys

w = json.load(open(sys.argv[1]))
excluded = []
for r in w["rules"]:
    if r["derive"] and any(a["n"] == 1 or a["c"] is not None for a in r["assume"]):
        excluded.append(r["id"])
        r["derive"] = []
w["excluded"] = excluded
json.dump(w, open(sys.argv[2], "w"), ensure_ascii=False)
print(f"導く規則 {sum(1 for r in w['rules'] if r['derive'])} 件を残し、{len(excluded)} 件を除いた")
