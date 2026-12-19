"""Exit check の感度: 違反を 1 つずつ入れて（未コミット）、exit_check.py が FAIL を返す検査を記録する。実行のたびに、木を元に戻す（追跡されたファイルだけ）。"""
import subprocess, re, json, os
os.chdir(subprocess.run("git rev-parse --show-toplevel", shell=True, capture_output=True, text=True).stdout.strip())
def sh(c): return subprocess.run(c, shell=True, capture_output=True, text=True)
def reset(): sh("git checkout -q -- . && git clean -fdq -e cscl/bootstrap/exit_check -e experiments/exit_check")
def edit(p, f): s = open(p, encoding="utf-8").read(); open(p, "w", encoding="utf-8").write(f(s))
SY = "cscl/library/syntax/syntax.yaml"; J = "cscl/library/ja_basic/ja_basic.yaml"
def m_disp(s):
    ms = re.findall(r"^  (r_[a-z_]+): \{is: law_relation, display: ([^}]+)\}", s, re.M); a, b = ms[3], ms[4]
    return s.replace(f"  {b[0]}: {{is: law_relation, display: {b[1]}}}", f"  {b[0]}: {{is: law_relation, display: {a[1]}}}")
def adr(): open("docs/adr/0099-試験.md", "w", encoding="utf-8").write("# 0099. 試験\n" + " ".join(f"ADR {n:04d}" for n in (4, 5, 6, 7, 8, 9, 12)) + "\n")
def lean(): os.makedirs("experiments/x", exist_ok=True); open("experiments/x/T.lean", "w").write("theorem t : foo = foo := rfl\n")
def neg(): os.makedirs("experiments/x", exist_ok=True); open("experiments/x/results.md", "w").write("# 試験\n\n## 限界\n限界はない。\n")
cases = [("M0 変異なし", lambda: None), ("M1 個体の表示語を重複（新規）", lambda: edit(SY, m_disp)),
         ("M2 ノードの表示語を重複", lambda: edit(J, lambda s: s.replace("j_animal: {display: 動物", "j_animal: {display: 発明", 1))),
         ("M3 ADR が 7 本を参照", adr), ("M4 Lean ファイルに autoImplicit false の行が欠けている", lean), ("M5 結果の文書に否定形の限界", neg)]
out = []
for name, f in cases:
    reset(); f()
    r = sh("python3 cscl/bootstrap/exit_check/exit_check.py --base origin/main")
    fails = [l.split("|")[1].strip() for l in r.stdout.splitlines() if "| FAIL |" in l]
    out.append({"変異": name, "FAIL の検査": fails, "終了コード": r.returncode}); print(out[-1], flush=True)
reset(); json.dump(out, open("experiments/exit_check/results/mutation.json", "w"), ensure_ascii=False, indent=1)
