#!/usr/bin/env python3
"""同じ字面の語が 2 つ以上の概念を指している（多義）とき、概念ごとに字面を分ける（ADR 0018 の移行の段 b）。1 回だけ実行する移行の道具。
{概念: 新しい字面} を、元の YAML の display と、辞書の語に反映する。どの概念が分かれる必要があったかは、辞書の法則（int_no_polysemy）が見つけたもの。"""
import re
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
NEW = {  # (ファイル, 概念): 字面
    ("cscl/library/signature/signature.yaml", "same"): "同じである（基礎の関係）",
    ("cscl/library/ontology/ontology.yaml", "above"): "上位である（基礎の関係）",
    ("cscl/library/ontology/ontology.yaml", "depend"): "依存する（基礎の関係）",
    ("cscl/library/syntax/syntax.yaml", "r_isverb"): "両端を持つので動詞である",
    ("cscl/library/syntax/syntax.yaml", "kind_is"): "個体の種類を、種類の関係として導く",
    ("cscl/library/syntax/syntax.yaml", "ind_kind_self"): "個体の種類を、個体の種類か上位である関係の起点とする",
}
for (f, cid), text in NEW.items():
    p = ROOT / f
    s = p.read_text(encoding="utf-8")
    pat = re.compile(r"^(  " + re.escape(cid) + r": \{[^\n]*?display: )([^,}\n]+)", re.M)
    assert len(pat.findall(s)) == 1, (f, cid, len(pat.findall(s)))
    p.write_text(pat.sub(lambda m: m.group(1) + text, s), encoding="utf-8")
DICT = ROOT / "cscl/library/ja_dict/ja_dict.yaml"
D = yaml.safe_load(open(DICT, encoding="utf-8"))
byt = {x["val"]["text"]: k for k, x in D["individuals"].items() if x.get("is") == "word"}
for (f, cid), text in NEW.items():
    if text not in byt:
        w = f"w{sum(1 for x in D['individuals'].values() if x.get('is') == 'word')}"
        assert w not in D["individuals"], w
        byt[text] = w
        D["individuals"][w] = {"is": "word", "val": {"text": text}}
    for fa in D["facts"]:
        if fa.get("is") == "v_refer" and fa.get("to") == cid:
            fa["from"] = byt[text]
yaml.safe_dump(D, open(DICT, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
print("分けた:", len(NEW))
