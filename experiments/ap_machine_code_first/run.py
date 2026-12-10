"""実験AP（#43 の最初の実験）: x86-64 Linux の最小の機械語を CSCL の領域として書き、(A) バイト列→実行可能ファイル→実行の結果を、
CSCL 側の実行の記録（runtime.py）の最後の状態と照合する。(B) 領域の定義があいまいになる書き方を、検査器が止めるかを数える。"""
import itertools, json, os, re, struct, subprocess, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
import yaml

BASE_CFG = """root: cscl/library/signature/signature.yaml
library:
  - cscl/library/ontology/*.yaml
  - cscl/library/syntax/*.yaml
  - cscl/library/runtime/*.yaml
  - cscl/library/std/*.yaml
  - cscl/library/ja_basic/*.yaml
  - cscl/library/en_basic/*.yaml
include: [{include}]
exclude: []
runs: [{runs}]
checkers: {{}}
"""
REL = "experiments/ap_machine_code_first"


def run_checker(domain_files, runs=(), tool="type_checker/type_checker.py"):
    cfg = HERE / "results" / "tmp_cfg.yaml"
    cfg.write_text(BASE_CFG.format(include=", ".join(f"{REL}/{f}" for f in domain_files), runs=", ".join(f"{REL}/{r}" for r in runs)))
    env = dict(os.environ, CSCL_CONFIG=f"{REL}/results/tmp_cfg.yaml")
    p = subprocess.run([sys.executable, "-I", str(ROOT / "cscl/bootstrap" / tool)], cwd=ROOT, env=env, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


# ---------------- A. 機械語のバイト列 → 実行可能ファイル → 実行 ----------------
REG_MOV = {"rax": 0xB8, "rdi": 0xBF}   # mov eax, imm32 / mov edi, imm32（レジスタ番号を opcode に足す形）


def encode(run):
    """CSCL の実行の記録の歩みを、バイト列にする。個体名 vNN の NN が値（言語に数がないため、名前の規約で読む）。"""
    code = b""
    for st in run["steps"]:
        verb = st["is"].split(".")[-1]
        if verb == "v_load":
            code += bytes([REG_MOV[st["from"]]]) + struct.pack("<I", int(st["to"][1:]))
        elif verb == "v_exit":
            code += bytes([0x0F, 0x05])
    return code


def elf(code):
    base, off = 0x400000, 64 + 56
    eh = b"\x7fELF" + bytes([2, 1, 1, 0]) + b"\0" * 8 + struct.pack("<HHIQQQIHHHHHH", 2, 62, 1, base + off, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    ph = struct.pack("<IIQQQQQQ", 1, 5, 0, base, base, off + len(code), off + len(code), 0x1000)
    return eh + ph + code


def run_elf(code):
    p = HERE / "results" / "prog.elf"
    p.write_bytes(elf(code)); p.chmod(0o755)
    r = subprocess.run([str(p)], capture_output=True)
    return r.returncode


def asm_bytes(src):
    d = HERE / "results"
    (d / "t.s").write_text(".globl _start\n.text\n_start:\n" + src)
    subprocess.run(["as", "--64", "-o", str(d / "t.o"), str(d / "t.s")], check=True)
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", str(d / "t.o"), str(d / "t.bin")], check=True)
    return (d / "t.bin").read_bytes()


def final_value(run, reg):
    """CSCL の実行の記録の最後の状態で、レジスタが指す値（個体名 vNN の NN）。runtime.py の Machine で歩みを進める。"""
    sys.path[:0] = [str(ROOT / "cscl/bootstrap/runtime"), str(ROOT / "cscl/bootstrap/type_checker")]
    import contextlib, io
    os.environ["CSCL_CONFIG"] = f"{REL}/results/tmp_cfg.yaml"
    with contextlib.redirect_stdout(io.StringIO()):
        import runtime as rt
        import type_checker as TC
    O = TC.load(TC.root_name())
    for _, name in TC.register_domains(O):
        TC.merge_domain(name, O)
    T = TC.Ontology(O)
    m = rt.Machine(T, run, "ap", "closed_world")
    for i, st in enumerate(run["steps"]):
        m.step(st["is"], {k: v for k, v in st.items() if k != "is"}, f"s{i}")
    vals = [a[1] for (rel, a), v in m.facts.items() if rel == "refer" and a[0] == reg and v is True]
    return [int(x[1:]) for x in vals], m.errors


out = {"A": [], "B": []}
code_ok, msg = run_checker(["domain/x86.yaml"], ["runs/*.yaml"])
out["base_checker"] = {"exit": code_ok, "tail": msg.strip().splitlines()[-1] if msg.strip() else ""}
code_run, msg_run = run_checker(["domain/x86.yaml"], ["runs/*.yaml"], "runtime/runtime.py")
out["base_runtime"] = {"exit": code_run, "tail": msg_run.strip().splitlines()[-1]}
for n in (0, 1, 42, 255):
    run = yaml.safe_load((HERE / "runs/exit42.yaml").read_text())
    for st in run["steps"]:
        if st.get("to") == "v42": st["to"] = f"v{n}"
        if st.get("new") == "v42": st["new"] = f"v{n}"
    run["individuals"].pop("v42"); run["individuals"][f"v{n}"] = {"is": "x86.value"}
    for f in run["facts"]: pass
    run["expect"] = [{"is": "refer", "from": "rdi", "to": f"v{n}"}]
    vals, errs = final_value(run, "rdi")
    code = encode(run)
    ref = asm_bytes(f"mov ${60},%eax\nmov ${n},%edi\nsyscall\n")
    real = run_elf(code)
    out["A"].append({"n": n, "cscl_final_rdi": vals, "cscl_errors": errs, "bytes": code.hex(), "as_bytes": ref.hex(), "same_bytes": code == ref,
                     "exit_code": real, "match": (not errs) and len(vals) == 1 and vals[0] % 256 == real})
# ---------------- B. 領域の定義があいまいになる書き方 ----------------
cases = [("base", ["domain/x86.yaml"]), ("a_duplicate_display", ["variants/a_duplicate_display.yaml"]),
         ("b_same_structure_other_name", ["variants/b_same_structure_other_name.yaml"]),
         ("c_conflicting_verb_same_display", ["variants/c_conflicting_verb_same_display.yaml"]),
         ("d_conflicting_verb_other_display", ["variants/d_conflicting_verb_other_display.yaml"]),
         ("e_no_use_of_syntax", ["variants/e_no_use_of_syntax.yaml"]),
         ("f_second_domain_arm", ["domain/x86.yaml", "variants/f_second_domain_arm.yaml"])]
for name, files in cases:
    rc, msg = run_checker(files)
    laws = sorted(set(re.findall(r"法則 (\w+)", msg)))
    out["B"].append({"case": name, "pass": rc == 0, "errors": len(re.findall(r"^ - ", msg, re.M)), "laws": laws,
                     "first": [l.strip() for l in msg.splitlines() if l.strip().startswith("-")][:2]})
(HERE / "results" / "summary.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))
print(json.dumps(out, ensure_ascii=False, indent=1))
