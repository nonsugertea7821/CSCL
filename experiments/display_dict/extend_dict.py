#!/usr/bin/env python3
"""辞書（ja_dict.yaml）を、基礎の関係・軸・個体の表示語まで広げる（ADR 0018 の移行の段 a）。
ノードの語は、すでに辞書にある。ここでは、display を持つ基礎の関係・軸・個体について、語（val.text）と、語から概念への文を足す。
同じ字面の語は 1 つにする（字面が同じ 2 つの概念は、語が 2 つの概念を指す = 多義として、辞書の法則が見つける）。
使い方: python3 experiments/display_dict/extend_dict.py   （リポジトリの根から。1 回だけ実行する移行の道具）"""
import glob
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
cfg = yaml.safe_load(open(ROOT / "cscl.yaml"))
files = ["cscl/library/signature/signature.yaml"]
for g in cfg["library"]:
    files += sorted(glob.glob(str(ROOT / g)))
files = [str(Path(f).resolve().relative_to(ROOT)) for f in files]
DICT = ROOT / "cscl/library/ja_dict/ja_dict.yaml"
D = yaml.safe_load(open(DICT, encoding="utf-8"))
words = {x["val"]["text"]: k for k, x in D["individuals"].items() if x.get("is") == "word"}
named = {f["to"] for f in D["facts"] if f.get("is") == "v_refer"}
n0 = len(words)
for p in files:
    Y = yaml.safe_load(open(ROOT / p, encoding="utf-8")) or {}
    for sec in ("base", "axes", "individuals"):
        for cid, x in (Y.get(sec) or {}).items():
            d = x.get("display") if isinstance(x, dict) else None
            if not d or x.get("is") == "word" or cid in named:
                continue
            if d not in words:
                w = f"w{len(words)}"
                words[d] = w
                D["individuals"][w] = {"is": "word", "val": {"text": d}}
            D["facts"].append({"is": "v_refer", "from": words[d], "to": cid})
            named.add(cid)
yaml.safe_dump(D, open(DICT, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
print(f"語 {n0} → {len(words)}、辞書の文 {len(named)}")
