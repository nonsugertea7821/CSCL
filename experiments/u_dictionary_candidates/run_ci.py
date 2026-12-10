"""結果を見たあとに足した: 実験U の V1（display を識別子に置換）で、CI の残りの検査（実行器の世界の対称性、構造の類の層の検査）も同じ結果になるか。
使い方: python -I run_ci.py"""
import os, subprocess, sys, tempfile, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as R

out = {}
for mode in ("base", "V1"):
    with tempfile.TemporaryDirectory() as d:
        R.make_copy(d, mode)
        for name, cmd, env in (("test_worlds", ["cscl/bootstrap/runtime/test_worlds.py"], {}),
                               ("sig_class_check", ["cscl/bootstrap/type_checker/type_checker.py"], {"CSCL_CONFIG": "cscl.sig_class.yaml"})):
            for f in ("cscl.sig_class.yaml",):
                if not os.path.exists(os.path.join(d, f)):
                    import shutil; shutil.copy(os.path.join(R.ROOT, f), os.path.join(d, f))
            e = dict(os.environ); e.update(env)
            r = subprocess.run([sys.executable, "-I", os.path.join(d, cmd[0])], cwd=d, capture_output=True, text=True, env=e)
            out[f"{mode}/{name}"] = dict(code=r.returncode, last=(r.stdout.strip().splitlines() or [""])[-1][:160], err=r.stderr[-200:])
            print(mode, name, r.returncode, out[f"{mode}/{name}"]["last"])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/ci_variants.json"), "w"), ensure_ascii=False, indent=1)
