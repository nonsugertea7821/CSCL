"""#248 型検査器が特別扱いする語（アンカー）の一覧と、ドメインの識別。手順は README。
使い方: python3 experiments/anchors/run.py all   （census・match・report を順に実行し、results/ に書く）
"""
import ast
import collections
import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "results"
SOURCES = ["cscl/bootstrap/type_checker/type_checker.py", "cscl/bootstrap/runtime/runtime.py"]
LAYERS = ["signature", "ontology", "syntax", "runtime", "std", "ja_basic", "en_basic"]
SECTIONS = ["base", "axes", "nodes", "individuals"]


def vocabulary():
    """層ごとの語。名前 → [(分類, 層)]。分類: 基礎の関係・軸・ノード・個体（個体は、法則の名前を別に数える）・文法の語。"""
    vocab = collections.defaultdict(list)
    for layer in LAYERS:
        for f in sorted((ROOT / "cscl/library" / layer).glob("*.yaml")):
            d = yaml.safe_load(f.read_text(encoding="utf-8")) or {}
            for sec in SECTIONS:
                for name, v in (d.get(sec) or {}).items():
                    cat = {"base": "基礎の関係", "axes": "軸", "nodes": "ノード", "individuals": "個体"}[sec]
                    if sec == "individuals" and isinstance(v, dict) and str(v.get("is", "")).split(".")[-1] in ("law_rule", "law_given"):
                        cat = "法則の名前"
                    vocab[name].append((cat, layer))
            for sect, words in ((d.get("grammar") or {}).items()):
                for w in words or []:
                    vocab[w].append(("文法の語", layer))
    return vocab


class Collector(ast.NodeVisitor):
    def __init__(self, path):
        self.path, self.stack, self.parents, self.items, self.fstrings = path, [], [], [], 0

    def generic_visit(self, node):
        self.parents.append(node)
        super().generic_visit(node)
        self.parents.pop()

    def visit_FunctionDef(self, node):
        self.stack.append(node.name)
        self.generic_visit(node)
        self.stack.pop()

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_JoinedStr(self, node):
        self.fstrings += 1   # f 文字列の中の定数は、組み立てで使う語なので、リテラルとして数えない（件数だけ記録）

    def visit_Constant(self, node):
        if isinstance(node.value, str):
            p = self.parents[-1] if self.parents else None
            ctx = type(p).__name__ if p else "Module"
            if isinstance(p, ast.Compare):
                ctx = "Compare"
            elif isinstance(p, ast.Dict) and node in p.keys:
                ctx = "DictKey"
            elif isinstance(p, (ast.Set, ast.List, ast.Tuple)):
                ctx = "Collection"
            elif isinstance(p, ast.Subscript):
                ctx = "Subscript"
            elif isinstance(p, ast.Call):
                ctx = "CallArg"
            self.items.append({"file": self.path, "line": node.lineno, "func": ".".join(self.stack) or "<module>", "ctx": ctx, "text": node.value})


def census():
    items, fstr = [], {}
    for rel in SOURCES:
        src = (ROOT / rel).read_text(encoding="utf-8")
        c = Collector(rel)
        c.visit(ast.parse(src))
        items += c.items
        fstr[rel] = c.fstrings
    return items, fstr


def match(items, vocab):
    anchors = [dict(it, kinds=sorted({k for k, _ in vocab[it["text"]]}), layers=sorted({l for _, l in vocab[it["text"]]}))
               for it in items if it["text"] in vocab]
    return anchors


def special(a, lines, laws_run, implemented):
    """特別扱いの内容の近似の分類（README 手順 4 の基準。結果を見る前に固定した）。"""
    line = lines[a["file"]][a["line"] - 1]
    if a["text"] in laws_run or a["text"] in implemented:
        return "意味を与える"
    if a["ctx"] in ("DictKey",):
        return "評価に組み込む"
    if a["ctx"] == "Compare" and "err(" in line:
        return "形の検査"
    if a["ctx"] == "Collection":
        return "評価に組み込む"
    return "その他"


def report():
    vocab = vocabulary()
    items, fstr = census()
    anchors = match(items, vocab)
    lines = {rel: (ROOT / rel).read_text(encoding="utf-8").splitlines() for rel in SOURCES}
    laws_run = {"unique_names", "step", "frame", "halt", "no_confusion"}
    implemented = {"replace", "every_step", "distinct", "recorded", "changes_state", "pre_rule", "post_rule", "law_check", "binding", "choice", "progress"}
    for a in anchors:
        a["special"] = special(a, lines, laws_run, implemented)
        a["source_line"] = lines[a["file"]][a["line"] - 1].strip()[:160]
    words = collections.defaultdict(lambda: {"occurrences": 0, "functions": set(), "kinds": set(), "layers": set(), "special": collections.Counter()})
    for a in anchors:
        w = words[a["text"]]
        w["occurrences"] += 1
        w["functions"].add(a["func"])
        w["kinds"] |= set(a["kinds"])
        w["layers"] |= set(a["layers"])
        w["special"][a["special"]] += 1
    by_kind, by_layer, by_special = collections.Counter(), collections.Counter(), collections.Counter()
    for t, w in words.items():
        for k in w["kinds"]:
            by_kind[k] += 1
        for l in w["layers"]:
            by_layer[l] += 1
        for s in w["special"]:
            by_special[s] += 1
    summary = {
        "literals_total": len(items), "literals_distinct": len({i["text"] for i in items}), "fstrings": fstr,
        "anchor_occurrences": len(anchors), "anchor_words": len(words),
        "words_by_kind": dict(by_kind), "words_by_layer": dict(by_layer), "words_by_special": dict(by_special),
        "by_file": {rel: len({a["text"] for a in anchors if a["file"] == rel}) for rel in SOURCES},
        "multi_definition_words": sorted(t for t in words if len(vocab[t]) > 1)[:20],
    }
    OUT.mkdir(exist_ok=True)
    (OUT / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1), encoding="utf-8")
    (OUT / "anchors.json").write_text(json.dumps(
        [{"word": t, "occurrences": w["occurrences"], "functions": sorted(w["functions"]), "kinds": sorted(w["kinds"]),
          "layers": sorted(w["layers"]), "special": dict(w["special"])} for t, w in sorted(words.items())],
        ensure_ascii=False, indent=1), encoding="utf-8")
    (OUT / "occurrences.json").write_text(json.dumps(anchors, ensure_ascii=False, indent=1), encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=1))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] in ("all", "report"):
        report()
    else:
        print(__doc__)
        sys.exit(2)
