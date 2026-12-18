"""追加 2 の確認（手順の調べること 3・5 と、検査器が辞書の領域を読んでいるかの対照）。使い方: python -I dict_forms_d2_check.py（リポジトリの根から）。"""
import os, sys, json, tempfile, copy
import yaml
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dict_forms as D, dict_forms_d2 as X

HERE = os.path.dirname(os.path.abspath(__file__))
docs = D.load_lib(); res = {}
P = "cscl/library/ja_dict/ja_dict.yaml"

def with_edit(edit, stage="b", mode="share"):
    with tempfile.TemporaryDirectory() as dst:
        X.build(dst, docs, stage, mode, "v_refer")
        d = yaml.safe_load(open(os.path.join(dst, P), encoding="utf-8")); edit(d)
        yaml.safe_dump(d, open(os.path.join(dst, P), "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
        code, lines, _ = X.run(dst)
        return code, lines[:3]

# 対照: 存在しない概念への文
def bad_ref(d): d["facts"].append({"is": "v_refer", "from": "w0", "to": "std.no_such_node"})
res["control_bad_concept"] = with_edit(bad_ref)
def bad_text(d): d["individuals"]["w0"]["val"] = {"text": 3}
res["control_text_number"] = with_edit(bad_text)
def bad_key(d): d["individuals"]["w0"]["val"] = {"label": "x"}
res["control_val_key"] = with_edit(bad_key)
# 対照の追加（最初の対照 3 件がすべて通ったため、検査器が辞書の領域のどこを見るかを調べる 3 件を足した）
def bad_verb(d): d["facts"].append({"is": "no_such_verb", "from": "w0", "to": "std.v_transfer"})
res["control_unknown_verb"] = with_edit(bad_verb)
def bad_kind(d): d["individuals"]["w0"]["is"] = "no_such_kind"
res["control_individual_kind"] = with_edit(bad_kind)
def wrong_from(d): d["individuals"]["w0"]["is"] = "std.v_transfer"
res["control_word_is_verb_kind"] = with_edit(wrong_from)
# 5. 同義（私が置いた例）
def syn(d):
    d["individuals"]["w_en_go"] = {"is": "word", "val": {"text": "move"}}
    d["facts"].append({"is": "v_refer", "from": "w_en_go", "to": "ja_basic.j_go"})
res["synonym_j_go_move"] = with_edit(syn)
# 3. 読み戻し: 辞書の領域の YAML だけから 概念 → 語 を作る（共有型）
with tempfile.TemporaryDirectory() as dst:
    X.build(dst, docs, "b", "share", "v_refer")
    d = yaml.safe_load(open(os.path.join(dst, P), encoding="utf-8"))
words = {k: v["val"]["text"] for k, v in d["individuals"].items() if "val" in v}
back = {}
for f in d["facts"]:
    if f["is"] == "v_refer": back.setdefault(f["to"], []).append(words[f["from"]])
es = D.entries(docs)
want = {}
for dom, sec, k, w, v in es:
    if dom in X.DEFAULT_DOMS + ["signature"] and sec in ("nodes", "individuals"):
        want.setdefault(k if dom == "ja_dict" else f"{dom}.{k}", []).append(w)
res["readback_equal"] = {k: sorted(v) for k, v in back.items()} == {k: sorted(v) for k, v in want.items()}
res["same_name_node_and_individual"] = [k for k, v in want.items() if len(v) > 1]
res["readback_concepts"] = len(back)
res["multi_word_individuals"] = [(words[k], len([f for f in d["facts"] if f["from"] == k])) for k in words if len([f for f in d["facts"] if f["from"] == k]) > 1]
json.dump(res, open(os.path.join(HERE, "results", "d2_check.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False, indent=1))
