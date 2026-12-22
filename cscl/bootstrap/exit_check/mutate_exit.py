"""Exit check の感度: 違反を 1 つずつ入れて（未コミット）、exit_check.py が FAIL を返す検査を記録する。実行のたびに、木を元に戻す（追跡されたファイルだけ）。"""
import subprocess, re, json, os
os.chdir(subprocess.run("git rev-parse --show-toplevel", shell=True, capture_output=True, text=True).stdout.strip())
def sh(c): return subprocess.run(c, shell=True, capture_output=True, text=True)
def reset(): sh("git checkout -q -- . && git clean -fdq -e cscl/bootstrap/exit_check -e experiments/exit_check")
def edit(p, f): s = open(p, encoding="utf-8").read(); open(p, "w", encoding="utf-8").write(f(s))
DICT = "cscl/library/ja_dict/ja_dict.yaml"
def share(a, b):
    """辞書で、概念 b を、概念 a と同じ語が指すようにする（同じ字面の語が 2 つの概念を指す）。"""
    def f(s):
        w = re.search(r"- is: v_refer\n  from: (w\d+)\n  to: " + re.escape(a) + r"\n", s).group(1)
        return re.sub(r"(- is: v_refer\n  from: )w\d+(\n  to: " + re.escape(b) + r"\n)", lambda m: m.group(1) + w + m.group(2), s, count=1)
    return f
def adr(): open("docs/adr/0099-試験.md", "w", encoding="utf-8").write("# 0099. 試験\n" + " ".join(f"ADR {n:04d}" for n in (13, 4)) + "\n")
def lean(): os.makedirs("experiments/x", exist_ok=True); open("experiments/x/T.lean", "w").write("theorem t : foo = foo := rfl\n")
def neg(): os.makedirs("experiments/x", exist_ok=True); open("experiments/x/results.md", "w").write("# 試験\n\n## 限界\n限界はない。\n")
cases = [("M0 変異なし", lambda: None), ("M1 個体の字面を重複（辞書で、2 つの個体を同じ語が指す）", lambda: edit(DICT, share("r_parent", "r_ancestor"))),
         ("M2 ノードの字面を重複（辞書で、2 つのノードを同じ語が指す）", lambda: edit(DICT, share("ja_basic.j_animal", "ja_basic.j_invention"))),
         ("M3 ADR の参照の閉包が base を超える（ADR 0013 と 0004 を参照）", adr), ("M4 Lean ファイルに autoImplicit false の行が欠けている", lean), ("M5 結果の文書に否定形の限界", neg)]
out = []
for name, f in cases:
    reset(); f()
    r = sh("python3 cscl/bootstrap/exit_check/exit_check.py --base origin/main")
    fails = [l.split("|")[1].strip() for l in r.stdout.splitlines() if "| FAIL |" in l]
    out.append({"変異": name, "FAIL の検査": fails, "終了コード": r.returncode}); print(out[-1], flush=True)
reset(); json.dump(out, open("experiments/exit_check/results/mutation.json", "w"), ensure_ascii=False, indent=1)
