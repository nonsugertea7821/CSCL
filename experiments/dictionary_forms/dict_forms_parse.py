"""追加 1: 語 → 概念の向き（読み込み）。語から概念を引くとき、条件を足すごとに 1 つに決まる語の数。
使い方: python -I dict_forms_parse.py（リポジトリの根から）。dict_forms.py の関数を使う。"""
import os, sys, json
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dict_forms as D

docs = D.load_lib(); es = D.entries(docs)
def key_none(e): return ()
def key_dom(e): return (e[0],)
def key_sec(e): return (e[1],)
def key_sec_is(e): return (e[1], e[4].get("is") or e[4].get("extends") or "")
def key_dom_sec(e): return (e[0], e[1])
def key_dom_sec_is(e): return (e[0], e[1], e[4].get("is") or e[4].get("extends") or "")
res = {}
for name, f in [("条件なし", key_none), ("種類（節）", key_sec), ("種類＋is/extends", key_sec_is), ("領域", key_dom), ("領域＋種類", key_dom_sec), ("領域＋種類＋is/extends", key_dom_sec_is)]:
    g = defaultdict(set)
    for e in es: g[(e[3],) + f(e)].add((e[0], e[1], e[2]))
    amb = [k for k, v in g.items() if len(v) > 1]
    res[name] = {"語（条件つき）の数": len(g), "概念が 2 以上の語": len(amb), "例": [k[0] for k in amb]}
print(json.dumps(res, ensure_ascii=False, indent=1))
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "parse.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
