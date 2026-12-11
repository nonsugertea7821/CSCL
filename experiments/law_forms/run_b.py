"""手順 B（ライブラリの実データ）。使い方: python3 -I experiments/law_forms/run_b.py → results/summary_b.json。判定はしない。
cscl/ を複製し、syntax.yaml に探りの法則を足して型検査する。
  probe_one_name_all: 2つが存在し、同じでないなら、r_differ（one_name の前提 r_pair を、異なる全ての組に広げたもの）
  probe_all_differ: 手順 B の2回目で足した。r_pair を前提にしない lacks（probe_lacks）から、全ての異なる組が probe_differ か（式の集合が同じ組の数が、違反の数になる）
  probe_pair_count: r_pair の組は、同じである（r_pair の組は異なるので、違反の数が r_pair の（順序つきの）組の数になる）"""
import contextlib, io, json, os, re, shutil, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent; ROOT = HERE.parents[1]
TMP = HERE / "results" / "tmp" / "probe"
if TMP.exists(): shutil.rmtree(TMP)
TMP.mkdir(parents=True)
shutil.copytree(ROOT / "cscl", TMP / "cscl", ignore=shutil.ignore_patterns("__pycache__", "trial"))
shutil.copy(ROOT / "cscl.yaml", TMP / "cscl.yaml")
p = TMP / "cscl/library/syntax/syntax.yaml"; t = p.read_text(encoding="utf-8")
ind_anchor = [l for l in t.splitlines() if l.startswith("  one_name: {is: law_rule")][0]
fact_anchor = "  - {is: v_require, from: one_name, to: {is: r_differ, from: var1, to: var2}}"
assert t.count(ind_anchor) == 1 and t.count(fact_anchor) == 1
REL = ["  probe_lacks: {is: law_relation, display: 探り（r_pair を前提にしない lacks）}", "  probe_differ: {is: law_relation, display: 探り（r_pair を前提にしない differ）}"]
REL += ["  probe_hasacc: {is: law_relation, display: 探り（積み上がった式を持つ）}"]
LAWS3 = ["  probe_hasacc_law: {is: law_rule, display: 探り（積み上がった式を持つ語）}", "  probe_noacc_pair: {is: law_rule, display: 探り（積み上がった式を持たない2つ）}"]
FACTS3 = ["  - {is: v_assume, from: probe_hasacc_law, to: {is: r_acc, from: var1, to: var2}}", "  - {is: v_derive, from: probe_hasacc_law, to: {is: probe_hasacc, from: var1}}",
          "  - {is: v_assume, from: probe_noacc_pair, to: {is: exists, from: var1}}", "  - {is: v_assume, from: probe_noacc_pair, to: {is: exists, from: var2}}",
          "  - {is: v_assume, from: probe_noacc_pair, to: {is: same, from: var1, to: var2, neg: true}}",
          "  - {is: v_assume, from: probe_noacc_pair, to: {is: probe_hasacc, from: var1, neg: true}}", "  - {is: v_assume, from: probe_noacc_pair, to: {is: probe_hasacc, from: var2, neg: true}}",
          "  - {is: v_require, from: probe_noacc_pair, to: {is: same, from: var1, to: var2}}"]
LAWS2 = ["  probe_lacks_all: {is: law_rule, display: 探り（r_pair を外した lacks）}", "  probe_differ_l: {is: law_rule, display: 探り（左）}", "  probe_differ_r: {is: law_rule, display: 探り（右）}",
         "  probe_all_differ: {is: law_rule, display: 探り（異なる全ての組が probe_differ）}"]
FACTS2 = ["  - {is: v_assume, from: probe_lacks_all, to: {is: exists, from: var1}}", "  - {is: v_assume, from: probe_lacks_all, to: {is: r_acc, from: var2, to: var3}}",
          "  - {is: v_assume, from: probe_lacks_all, to: {is: r_has, from: var1, to: var3, neg: true}}", "  - {is: v_derive, from: probe_lacks_all, to: {is: probe_lacks, from: var1, to: var2}}",
          "  - {is: v_assume, from: probe_differ_l, to: {is: probe_lacks, from: var1, to: var2}}", "  - {is: v_derive, from: probe_differ_l, to: {is: probe_differ, from: var1, to: var2}}",
          "  - {is: v_assume, from: probe_differ_r, to: {is: probe_lacks, from: var2, to: var1}}", "  - {is: v_derive, from: probe_differ_r, to: {is: probe_differ, from: var1, to: var2}}",
          "  - {is: v_assume, from: probe_all_differ, to: {is: exists, from: var1}}", "  - {is: v_assume, from: probe_all_differ, to: {is: exists, from: var2}}",
          "  - {is: v_assume, from: probe_all_differ, to: {is: same, from: var1, to: var2, neg: true}}", "  - {is: v_require, from: probe_all_differ, to: {is: probe_differ, from: var1, to: var2}}"]
ind = ["  probe_one_name_all: {is: law_rule, display: 探り（異なる全ての組が r_differ）}", "  probe_pair_count: {is: law_rule, display: 探り（r_pair の組の数を、違反で数える）}"]
facts = ["  - {is: v_assume, from: probe_one_name_all, to: {is: exists, from: var1}}", "  - {is: v_assume, from: probe_one_name_all, to: {is: exists, from: var2}}",
         "  - {is: v_assume, from: probe_one_name_all, to: {is: same, from: var1, to: var2, neg: true}}",
         "  - {is: v_require, from: probe_one_name_all, to: {is: r_differ, from: var1, to: var2}}",
         "  - {is: v_assume, from: probe_pair_count, to: {is: r_pair, from: var1, to: var2}}",
         "  - {is: v_require, from: probe_pair_count, to: {is: same, from: var1, to: var2}}"]
t = t.replace(ind_anchor, ind_anchor + "\n" + "\n".join(ind + REL + LAWS2 + LAWS3)).replace(fact_anchor, fact_anchor + "\n" + "\n".join(facts + FACTS2 + FACTS3))
p.write_text(t, encoding="utf-8")
CODE = r'''
import contextlib, io, json, sys
sys.path.insert(0, "cscl/bootstrap/type_checker")
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    import type_checker as tc
    T, O, Dm = tc.build()
    sf = T.syntax_facts()
n_exists = sum(1 for r, xs in sf if r == "exists")
json.dump({"errors": list(tc.errors), "n_exists": n_exists}, open("out.json", "w"), ensure_ascii=False)
'''
subprocess.run([sys.executable, "-I", "-c", CODE], cwd=TMP, env=dict(os.environ), capture_output=True, text=True)
r = json.loads((TMP / "out.json").read_text(encoding="utf-8"))
by = {}
for e in r["errors"]:
    m = re.search(r"法則 (\w+)", e); k = m.group(1) if m else "その他"; by[k] = by.get(k, 0) + 1
n = r["n_exists"]
out = {"違反の数（法則名ごと）": by, "存在する語の数 n": n, "異なる全ての順序つきの組 n(n-1)": n * (n - 1),
       "誤りの総数": len(r["errors"]), "その他の誤り": [e[:200] for e in r["errors"] if not re.search(r"法則 probe_", e)][:5]}
(HERE / "results").mkdir(exist_ok=True)
(HERE / "results" / "summary_b.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps(out, ensure_ascii=False))
