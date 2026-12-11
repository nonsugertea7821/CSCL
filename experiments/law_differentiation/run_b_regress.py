"""手順 B の限界の確認: 検査器の変更（run_b.py の patch_checker）が、既存の入力で元と同じ結果を出すか。
複製した cscl/ に変更を当て、CI と同じ5つ（検査本体、sig_class 設定の検査、test_worlds、test_strata、test_limits）を走らせ、元の検査器の出力と比べる。→ results/summary_b_regress.json"""
import json, os, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib, run_b
CMDS = [("type_checker", "cscl/bootstrap/type_checker/type_checker.py", {}), ("sig_class_config", "cscl/bootstrap/type_checker/type_checker.py", {"CSCL_CONFIG": "cscl.sig_class.yaml"}),
        ("test_worlds", "cscl/bootstrap/runtime/test_worlds.py", {}), ("test_strata", "cscl/bootstrap/type_checker/test_strata.py", {}), ("test_limits", "cscl/bootstrap/limits/test_limits.py", {})]
def run_all(d):
    out = {}
    for n, c, env in CMDS:
        p = subprocess.run([sys.executable, c], cwd=d, env=dict(os.environ, **env), capture_output=True, text=True)
        out[n] = (p.returncode, (p.stdout + p.stderr).strip()[-400:])
    return out
if __name__ == "__main__":
    orig = run_all(lib.make_copy("R_orig")); new = run_all(lib.make_copy("R_patched", checker_edit=run_b.patch_checker))
    res = {"original": orig, "patched": new, "same": orig == new}
    (lib.HERE / "results" / "summary_b_regress.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
    print("same:", orig == new); [print(k, v[0], v[1][:100]) for k, v in new.items()]
