"""実験V。使い方: python -I run.py（リポジトリのどこからでも）。"""
import os, sys, shutil, subprocess, tempfile, json, collections
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))

SYN = "cscl/library/syntax/syntax.yaml"
RT = "cscl/library/runtime/runtime.yaml"
TC = "cscl/bootstrap/type_checker/type_checker.py"
RN = "cscl/bootstrap/runtime/runtime.py"

W_LINE = "  closed_world: {display: 閉世界（書かれていない文は偽）, extends: world, val: {truth: false}}\n"
VP_LINE = "  v_presume: {display: 前提として置くと述べる, extends: v_refer, from: domain, to: world}\n"

def sub(path, old, new):
    s = open(path, encoding="utf-8").read()
    assert old in s, (path, old)
    open(path, "w", encoding="utf-8").write(s.replace(old, new, 1))

def variant_syntax(d, v):
    p = os.path.join(d, SYN)
    if v == "A":
        sub(p, W_LINE, W_LINE
            + "  completion_world: {display: 完備化の世界（書かれた規則の完備化が成り立つ）, extends: world, val: {truth: false}}\n"
            + "  perfect_world: {display: 完全モデルを選ぶ世界, extends: world, val: {truth: false}}\n")
        sub(p, "  world: [world, closed_world]", "  world: [world, closed_world, completion_world, perfect_world]")
    if v == "B":
        sub(p, VP_LINE, VP_LINE + "  v_close: {display: 関係を閉じると述べる, extends: v_refer, from: domain, to: any}\n")
        sub(p, "  use_word: [v_use, v_presume]", "  use_word: [v_use, v_presume, v_close]")
        sub(os.path.join(d, RT), "  - {is: v_presume, from: runtime, to: closed_world}\n",
            "  - {is: v_presume, from: runtime, to: closed_world}\n  - {is: v_close, from: runtime, to: neg}\n")
    if v == "C":
        sub(p, W_LINE, W_LINE
            + "  model_kind: {display: モデルの選び方, extends: definition, mod: refer_from_facts}\n"
            + "  perfect_model: {display: 完全モデル, extends: model_kind}\n"
            + "  stable_model: {display: 安定モデル, extends: model_kind}\n"
            + "  v_select: {display: モデルの選び方を述べる, extends: v_refer, from: domain, to: model_kind}\n")
        sub(p, "  use_word: [v_use, v_presume]", "  use_word: [v_use, v_presume, v_select]")
        sub(os.path.join(d, RT), "  - {is: v_presume, from: runtime, to: closed_world}\n",
            "  - {is: v_presume, from: runtime, to: closed_world}\n  - {is: v_select, from: runtime, to: perfect_model}\n")

    # --- 結果を見たあとに足した変形（A、C が one_name・式がない で落ちたため。元の A、C は消さない）---
    if v == "A2":
        sub(p, W_LINE, W_LINE
            + "  completion_world: {display: 完備化の世界（書かれた規則の完備化が成り立つ）, extends: world, val: {truth: false, scope: rule_heads}}\n"
            + "  perfect_world: {display: 完全モデルを選ぶ世界, extends: world, val: {truth: false, model: perfect}}\n")
        sub(p, "  world: [world, closed_world]", "  world: [world, closed_world, completion_world, perfect_world]")
    if v == "C2":
        sub(p, W_LINE, W_LINE
            + "  model_kind: {display: モデルの選び方, extends: definition, mod: refer_from_facts}\n"
            + "  perfect_model: {display: 完全モデル, extends: model_kind, val: {model: perfect}}\n"
            + "  stable_model: {display: 安定モデル, extends: model_kind, val: {model: stable}}\n"
            + "  v_select: {display: モデルの選び方を述べる, extends: v_refer, from: domain, to: model_kind}\n")
        sub(p, "  use_word: [v_use, v_presume]", "  use_word: [v_use, v_presume, v_select]")
        sub(os.path.join(d, RT), "  - {is: v_presume, from: runtime, to: closed_world}\n",
            "  - {is: v_presume, from: runtime, to: closed_world}\n  - {is: v_select, from: runtime, to: perfect_model}\n")

def variant_code(d, v):
    """検査器・実行器の名前表に、足した語を加える。返り値は足した行数。"""
    n = 0
    if v == "A":
        sub(os.path.join(d, TC), '"world": {"world", "closed_world"}}', '"world": {"world", "closed_world", "completion_world", "perfect_world"}}')
        sub(os.path.join(d, RN), 'WORLDS = {"closed_world": False, "world": None}', 'WORLDS = {"closed_world": False, "world": None, "completion_world": False, "perfect_world": False}')
        n = 2
    if v == "A2":
        sub(os.path.join(d, TC), '"world": {"world", "closed_world"}}', '"world": {"world", "closed_world", "completion_world", "perfect_world"}}')
        sub(os.path.join(d, RN), 'WORLDS = {"closed_world": False, "world": None}', 'WORLDS = {"closed_world": False, "world": None, "completion_world": False, "perfect_world": False}')
        n = 2
    if v == "C2":
        sub(os.path.join(d, TC), '"use_word": {"v_use", "v_presume"}', '"use_word": {"v_use", "v_presume", "v_select"}')
        n = 1
    if v == "B":
        sub(os.path.join(d, TC), '"use_word": {"v_use", "v_presume"}', '"use_word": {"v_use", "v_presume", "v_close"}')
        n = 1
    if v == "C":
        sub(os.path.join(d, TC), '"use_word": {"v_use", "v_presume"}', '"use_word": {"v_use", "v_presume", "v_select"}')
        n = 1
    return n

def make_copy(d, v=None, code=False):
    for item in ("cscl", "cscl.yaml", "cscl.sig_class.yaml"):
        src = os.path.join(ROOT, item)
        if os.path.isdir(src):
            shutil.copytree(src, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__"))
        else:
            shutil.copy(src, os.path.join(d, item))
    n = 0
    if v and v != "base":
        variant_syntax(d, v)
        if code:
            n = variant_code(d, v)
    return n

CHECKS = (("type_checker", "cscl/bootstrap/type_checker/type_checker.py", {}),
          ("test_worlds", "cscl/bootstrap/runtime/test_worlds.py", {}),
          ("sig_class", "cscl/bootstrap/type_checker/type_checker.py", {"CSCL_CONFIG": "cscl.sig_class.yaml"}))

def run_checks(d):
    out = {}
    for name, script, env in CHECKS:
        e = dict(os.environ); e.update(env)
        r = subprocess.run([sys.executable, "-I", os.path.join(d, script)], cwd=d, capture_output=True, text=True, env=e)
        lines = (r.stdout.strip().splitlines() or [""])
        out[name] = dict(code=r.returncode, first_errors=[l[:200] for l in lines[:4]], last=lines[-1][:200], stderr=r.stderr[-200:])
    return out

def neg_stats():
    sys.path.insert(0, os.path.join(ROOT, "cscl/bootstrap/type_checker"))
    os.chdir(ROOT)
    import type_checker as T
    Tc, O, Dm, out = T.check_all()
    rs = T.law_rules(Tc.O)
    neg = collections.Counter(); n_neg = 0
    for lid, l in rs:
        ng = {T.atom(f)[1] for f in l["assume"] if T.atom(f)[0]}
        if ng:
            n_neg += 1
        for r in ng:
            neg[r] += 1
    return dict(rules=len(rs), rules_with_negation=n_neg, negated_relations=len(neg), by_relation=dict(neg.most_common()))

if __name__ == "__main__":
    only = sys.argv[1:]   # 追加した変形だけ走らせるとき: python -I run.py A2 C2（結果は summary_<名前>.json）
    res = {}
    for v in (only or ("base", "A", "B", "C")):
        for code in ((False,) if v == "base" else (False, True)):
            with tempfile.TemporaryDirectory() as d:
                n = make_copy(d, v, code)
                r = run_checks(d)
            key = f"{v}/{'code' if code else 'syntax_only'}"
            res[key] = dict(code_lines_added=n, checks=r)
            print(key, {k: x["code"] for k, x in r.items()}, "code_lines", n)
    if not only:
        res["negation"] = neg_stats()
        print(res["negation"]["rules"], res["negation"]["rules_with_negation"], res["negation"]["negated_relations"])
    json.dump(res, open(os.path.join(HERE, "results", "summary%s.json" % ("_" + "_".join(only) if only else "")), "w"), ensure_ascii=False, indent=1)
