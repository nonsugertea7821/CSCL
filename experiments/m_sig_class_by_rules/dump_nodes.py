"""実験M: 別名を足した体系の写しから、ノード N と参照の類（sig_classes）を JSON に書き出す。
使い方: python dump_nodes.py <段: base|d0|d1> <出力ディレクトリ> [CMT のルート]"""
import contextlib, importlib.util, io, json, shutil, sys, tempfile
from pathlib import Path
import yaml

stage, OUT = sys.argv[1], Path(sys.argv[2]).resolve()
CMT = Path(sys.argv[3] if len(sys.argv) > 3 else "/home/user/cmt").resolve()
OUT.mkdir(parents=True, exist_ok=True)
spec = importlib.util.spec_from_file_location("sbs", CMT / "exp/experiments/sys_same_by_structure.py")
sbs = importlib.util.module_from_spec(spec); spec.loader.exec_module(sbs)
text = (CMT / "exp/src/subj.yaml").read_text(encoding="utf-8")
xs, verbs, add = sbs.aliases(yaml.safe_load(text)["nodes"], stage)
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    shutil.copy(CMT / "cscl.yaml", tmp / "cscl.yaml")
    shutil.copytree(CMT / "cscl", tmp / "cscl", ignore=shutil.ignore_patterns("__pycache__"))
    (tmp / "exp").mkdir()
    shutil.copytree(CMT / "exp/src", tmp / "exp/src", ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copytree(CMT / "exp/tests", tmp / "exp/tests")
    if add:
        (tmp / "exp/src/subj.yaml").write_text(sbs.inject(text, add), encoding="utf-8")
    sys.path[:0] = [str(tmp / "cscl/bootstrap/type_checker")]
    sys.argv = sys.argv[:1]
    with contextlib.redirect_stdout(io.StringIO()):
        import type_checker as tc
        T, O, Dm = tc.build()
    N = dict(T.N)
    cls = tc.sig_classes(N)
json.dump({"N": N, "cls": cls}, open(OUT / f"nodes_{stage}.json", "w"), ensure_ascii=False, default=str)
print(stage, len(N), "ノード", len(set(cls.values())), "類")
