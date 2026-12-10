"""実験AI。使い方: python3 -I experiments/ai_axis_node_existing_syntax/run.py"""
import collections, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
SYN = "cscl/library/syntax/syntax.yaml"; TC = "cscl/bootstrap/type_checker/type_checker.py"
def copy_to(d):
    for item in ("cscl", "cscl.yaml", "cscl.sig_class.yaml"):
        s = os.path.join(ROOT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
def run_tc(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, TC)], cwd=d, capture_output=True, text=True)
    n = re.search(r"検査に失敗: (\d+) 件", r.stdout)
    lines = [l for l in r.stdout.splitlines() if l.startswith(" - ")]
    laws = collections.Counter(m.group(1) for l in lines for m in [re.match(r" - 法則 (\w+)", l)] if m)
    pairs = collections.defaultdict(set)
    for l in lines:
        m = re.match(r" - 法則 (\w+).*var1=([\w.]+), var2=([\w.]+)", l)
        if m and "axis" in m.group(2) + m.group(3): pairs[m.group(1)].add(tuple(sorted((m.group(2), m.group(3)))))
    return dict(ok=r.returncode == 0, failures=int(n.group(1)) if n else 0, by_law=dict(laws),
                axis_pairs={k: sorted(v) for k, v in pairs.items()}, first=[l[:220] for l in lines[:4]], head=r.stdout.strip().splitlines()[:1], err=r.stderr[-200:])
src = open(os.path.join(ROOT, SYN), encoding="utf-8").read()
verbs = set(re.findall(r"^  (v_\w+):", src + open(os.path.join(ROOT, "cscl/library/ontology/ontology.yaml"), encoding="utf-8").read(), re.M))
AX = {"count": ("any", "number"), "amount": ("any", "number"), "ratio": ("part", "number"), "order": ("after", "number"), "text": ("refer", "literal")}
SRCV = {"refer": "v_refer", "part": "v_compose", "after": next((v for v in ("v_after", "v_come_after") if v in verbs), None)}
def vt(t): return f"{{of: [v_compose, to], with: {t}}}"
def line(n, body): return f"  {n}: {{display: {n}, {body}}}\n"
def v_I1(): return "".join(line(f"axis_{a}", f"extends: axis, mod: {vt(t)}") for a, (s, t) in AX.items())
def v_I2():
    out = ""
    for a, (s, t) in AX.items():
        v = SRCV.get(s)
        mods = vt(t) + (f", {{of: [{v}, from]}}" if v else "")
        out += line(f"axis_{a}", f"extends: axis, mod: [{mods}]")
    return out
def v_I3():
    out = "".join(line(f"axis_from_{s}", f"extends: axis, mod: {{of: [{v}, from]}}") for s, v in SRCV.items() if v)
    for a, (s, t) in AX.items():
        out += line(f"axis_{a}", f"extends: {'axis_from_' + s if SRCV.get(s) else 'axis'}, mod: {vt(t)}")
    return out
def v_I4():
    return (line("truth_value", "extends: value, mod: {of: [v_refer, from], with: word}") + line("model_value", "extends: value, mod: {of: [v_refer, from], with: sentence}")
            + line("axis_truth", "extends: axis, mod: " + vt("truth_value")) + line("axis_model", "extends: axis, mod: " + vt("model_value")))
def v_I5():
    return (line("axis_yen", "extends: axis, mod: " + vt("number")) + line("axis_dollar", "extends: axis, mod: [" + vt("number") + ", {of: [v_depend, from], with: axis_yen}]")
            + line("axis_euro", "extends: axis, mod: [" + vt("number") + ", {of: [v_depend, from], with: axis_yen}]"))
def v_I6():
    return (line("japan", "extends: information_entity, val: {text: JP}") + line("us", "extends: information_entity, val: {text: US}")
            + line("axis_yen", "extends: axis, mod: [" + vt("number") + ", {of: [v_depend, from], with: japan}]")
            + line("axis_dollar", "extends: axis, mod: [" + vt("number") + ", {of: [v_depend, from], with: us}]"))
# 追加の変種（1つのノードに足せる限定は1つだけ（法則 single）と分かったので、特徴ごとに extends で連ねる）
def v_I5b():
    return (line("axis_yen", "extends: axis, mod: " + vt("number")) + line("axis_dollar", "extends: axis_yen, mod: {of: [v_depend, from], with: axis_yen}")
            + line("axis_euro", "extends: axis_yen, mod: {of: [v_depend, from], with: axis_yen}"))
def v_I6b():
    return (line("japan", "extends: information_entity, val: {text: JP}") + line("us", "extends: information_entity, val: {text: US}")
            + line("axis_num", "extends: axis, mod: " + vt("number"))
            + line("axis_yen", "extends: axis_num, mod: {of: [v_depend, from], with: japan}")
            + line("axis_dollar", "extends: axis_num, mod: {of: [v_depend, from], with: us}"))
def v_I6c():
    return (line("japan", "extends: information_entity") + line("us", "extends: information_entity")
            + line("axis_num", "extends: axis, mod: " + vt("number"))
            + line("axis_yen", "extends: axis_num, mod: {of: [v_depend, from], with: japan}")
            + line("axis_dollar", "extends: axis_num, mod: {of: [v_depend, from], with: us}"))
VARIANTS = dict(I1=v_I1, I2=v_I2, I3=v_I3, I4=v_I4, I5=v_I5, I6=v_I6, I5b=v_I5b, I6b=v_I6b, I6c=v_I6c)
anchor = [l for l in src.splitlines(True) if l.startswith("  value: {display: 値")][0]
res = {"verbs_after": SRCV.get("after"), "variants": {}}
for name, f in VARIANTS.items():
    with tempfile.TemporaryDirectory() as d:
        copy_to(d); p = os.path.join(d, SYN)
        s = open(p, encoding="utf-8").read(); open(p, "w", encoding="utf-8").write(s.replace(anchor, anchor + f(), 1))
        res["variants"][name] = dict(nodes=f(), result=run_tc(d))
    r = res["variants"][name]["result"]; print(name, r["ok"], r["failures"], r["by_law"], r["axis_pairs"].get("one_name"), r["first"][:1], flush=True)
json.dump(res, open(os.path.join(HERE, "results", "summary.json"), "w"), ensure_ascii=False, indent=1)
