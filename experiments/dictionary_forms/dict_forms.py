"""辞書の 2 つの型を、現行ライブラリの実データで測る。使い方: python -I dict_forms.py（リポジトリの根から）。"""
import json, os, shutil, subprocess, sys, tempfile, contextlib, io
from collections import Counter, defaultdict
import yaml

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
LIB = os.path.join(ROOT, "cscl", "library")
SECTIONS = ("nodes", "individuals", "base", "axes")


def load_lib():
    docs = {}
    for dirpath, _, files in sorted(os.walk(LIB)):
        for fn in sorted(files):
            if fn.endswith(".yaml"):
                p = os.path.join(dirpath, fn)
                docs[os.path.relpath(p, ROOT)] = yaml.safe_load(open(p, encoding="utf-8"))
    return docs


def entries(docs):
    """[(領域, 種類, 識別子, 語, 属性)]"""
    out = []
    for path, d in docs.items():
        dom = d.get("domain", os.path.basename(os.path.dirname(path)))
        for sec in SECTIONS:
            for k, v in (d.get(sec) or {}).items():
                if isinstance(v, dict) and "display" in v:
                    out.append((dom, sec, k, v["display"], v))
    return out


def restore(docs_v1, dic):
    out = {}
    for path, d in docs_v1.items():
        d = dict(d)
        dom = d.get("domain", os.path.basename(os.path.dirname(path)))
        for sec in SECTIONS:
            if sec in d:
                s = {}
                for k, v in d[sec].items():
                    if isinstance(v, dict) and "display" in v:
                        v = dict(v); v["display"] = dic[dom][sec][k]
                    s[k] = v
                d[sec] = s
        out[path] = d
    return out


def strip_v1(docs):
    out = {}
    for path, d in docs.items():
        d = dict(d)
        for sec in SECTIONS:
            if sec in d:
                d[sec] = {k: ({**v, "display": f"id:{k}"} if isinstance(v, dict) and "display" in v else v) for k, v in d[sec].items()}
        out[path] = d
    return out


def run_checker(docs, tag):
    with tempfile.TemporaryDirectory() as dst:
        shutil.copytree(os.path.join(ROOT, "cscl"), os.path.join(dst, "cscl"))
        for path, d in docs.items():
            yaml.safe_dump(d, open(os.path.join(dst, path), "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
        shutil.copy(os.path.join(ROOT, "cscl.yaml"), os.path.join(dst, "cscl.yaml"))
        r = subprocess.run([sys.executable, "-I", os.path.join(dst, "cscl/bootstrap/type_checker/type_checker.py")], cwd=dst, capture_output=True, text=True)
        return r.returncode, r.stdout.strip().splitlines()


def main():
    docs = load_lib(); es = entries(docs); res = {}
    # 1. 所在
    loc = Counter((e[0], e[1]) for e in es)
    res["location"] = {f"{k[0]}/{k[1]}": v for k, v in sorted(loc.items())}
    res["total_entries"] = len(es)
    # 2. 語 → 概念、概念 → 語
    words = defaultdict(list)
    for dom, sec, k, w, v in es: words[w].append((dom, sec, k))
    multi = {w: v for w, v in words.items() if len(v) > 1}
    res["distinct_words"] = len(words)
    res["polysemy"] = [{"word": w, "concepts": [list(x) for x in v],
                        "same_section": len({x[1] for x in v}) == 1, "same_domain": len({x[0] for x in v}) == 1}
                       for w, v in multi.items()]
    concept_words = Counter((e[0], e[1], e[2]) for e in es)
    res["concepts_with_many_words"] = sum(1 for c in concept_words.values() if c > 1)
    # 3. 同義の候補（識別子と display を除く属性が同じノード）
    groups = defaultdict(list)
    for dom, sec, k, w, v in es:
        if sec != "nodes": continue
        sig = json.dumps({a: b for a, b in v.items() if a != "display"}, sort_keys=True, ensure_ascii=False, default=str)
        groups[sig].append((dom, k, w))
    syn = [g for g in groups.values() if len(g) > 1]
    res["synonym_candidates"] = {"groups": len(syn), "items": sum(len(g) for g in syn), "examples": syn[:8],
                                 "nodes": sum(1 for e in es if e[1] == "nodes")}
    # 4. 往復
    dic = defaultdict(lambda: defaultdict(dict))
    for dom, sec, k, w, v in es: dic[dom][sec][k] = w
    v1 = strip_v1(docs)
    back = restore(v1, dic)
    res["roundtrip_yaml_equal"] = all(back[p] == docs[p] for p in docs)
    res["roundtrip_files"] = len(docs)
    code0, out0 = run_checker(docs, "base")
    code1, out1 = run_checker(v1, "V1")
    code2, out2 = run_checker(back, "restored")
    res["checker"] = {"base": {"code": code0, "lines": len(out0), "first": out0[:2]},
                      "V1": {"code": code1, "lines": len(out1), "same_as_base": out1 == out0},
                      "restored": {"code": code2, "lines": len(out2), "same_as_base": out2 == out0}}
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results"), exist_ok=True)
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "summary.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps(res, ensure_ascii=False, indent=1)[:6000])


if __name__ == "__main__":
    main()
