"""表示語を取り出したときの検査の結果と、表示語の統計。使い方: python -I run.py"""
import copy, json, os, re, shutil, subprocess, sys, tempfile
from collections import Counter, defaultdict
import yaml

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))


def walk(x, f, key=None, ident=None):
    if isinstance(x, dict):
        return {k: (f(k, v, x, ident) if k == "display" else walk(v, f, k, ident)) for k, v in x.items()}
    if isinstance(x, list):
        return [walk(v, f, key, ident) for v in x]
    return x


def transform(doc, mode):
    """doc の nodes / individuals の display を、V1: 識別子に置き換え、V2: 削除する。"""
    def sub(section):
        out = {}
        for k, v in (doc.get(section) or {}).items():
            if isinstance(v, dict):
                v = dict(v)
                if "display" in v:
                    if mode == "V1":
                        v["display"] = f"id:{k}"
                    else:
                        del v["display"]
            out[k] = v
        return out
    d = dict(doc)
    for s in ("individuals", "nodes"):
        if s in d:
            d[s] = sub(s)
    return d


def make_copy(dst, mode):
    shutil.copytree(os.path.join(ROOT, "cscl"), os.path.join(dst, "cscl"))
    for dirpath, _, files in os.walk(os.path.join(dst, "cscl", "library")):
        for fn in files:
            if fn.endswith(".yaml"):
                p = os.path.join(dirpath, fn)
                doc = yaml.safe_load(open(p, encoding="utf-8"))
                if mode != "base":
                    doc = transform(doc, mode)
                yaml.safe_dump(doc, open(p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False)
    for f in ("cscl.yaml",):
        shutil.copy(os.path.join(ROOT, f), os.path.join(dst, f))


def run_checker(dst):
    env = dict(os.environ)
    r = subprocess.run([sys.executable, "-I", os.path.join(dst, "cscl/bootstrap/type_checker/type_checker.py")],
                       cwd=dst, capture_output=True, text=True, env=env)
    return r.returncode, r.stdout, r.stderr


def main():
    res = {}
    for mode in ("base", "V1", "V2"):
        with tempfile.TemporaryDirectory() as d:
            make_copy(d, mode)
            code, out, err = run_checker(d)
            lines = out.strip().splitlines()
            res[mode] = dict(code=code, first=lines[0] if lines else "", n_lines=len(lines),
                             errors=[l for l in lines if l.startswith(" - ")][:12], stderr=err[-300:])
    # 表示語の統計（基準）
    sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker"))
    import contextlib, io
    with contextlib.redirect_stdout(io.StringIO()):
        import type_checker as T
    O = T.load(T.root_name())
    for _, name in T.register_domains(O):
        T.merge_domain(name, O)
    N, I = O["nodes"], O["individuals"]
    words = defaultdict(list)
    for k, n in N.items():
        if n.get("display"):
            words[n["display"]].append(("node", k))
    for k, i in I.items():
        if isinstance(i, dict) and i.get("display"):
            words[i["display"]].append(("ind", k))
    multi = {w: v for w, v in words.items() if len(v) > 1}
    contains = sum(1 for k, n in N.items() if isinstance(n.get("extends"), str) and n["extends"] in N
                   and N[n["extends"]].get("display") and N[n["extends"]]["display"] in (n.get("display") or ""))
    withparent = sum(1 for k, n in N.items() if isinstance(n.get("extends"), str) and n["extends"] in N)
    stats = dict(nodes=len(N), individuals=len(I), distinct_words=len(words), multi_word_groups=len(multi),
                 multi_word_items=sum(len(v) for v in multi.values()),
                 examples=[(w, v) for w, v in list(multi.items())[:6]],
                 nodes_with_parent=withparent, display_contains_parent_display=contains)
    json.dump(dict(runs=res, stats=stats), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/summary.json"), "w"),
              ensure_ascii=False, indent=1)
    for m, r in res.items():
        print(m, "終了コード", r["code"], "|", r["first"][:100], "| 出力行", r["n_lines"])
        for e in r["errors"][:5]:
            print("   ", e[:160])
    print(json.dumps(stats, ensure_ascii=False)[:900])


if __name__ == "__main__":
    main()
