"""手順 A（ライブラリだけの変更。検査器は変えない）。使い方: python3 -I experiments/law_differentiation/run_a.py → results/summary_a.json。判定はしない。"""
import json, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lib
from lib import *

def jobs():
    J = []
    J.append(("A0_base/W0", "A0_base", None, None, "W0"))   # 変更なし。基準（誤り 0 のはず）
    ind, f = dax_unique_law()
    # V1: 概念と法則を daxlaw（library 層）に書く。文法の laws は変えない
    for w in ["W0"]: J.append((f"V1_nodes/{w}", "V1", None, law_file(NEW_NODES, [], []), w))
    for w in WORLDS: J.append((f"V1_law/{w}", "V1", None, law_file(NEW_NODES, ind, f), w))
    # V1b: 概念を syntax.yaml に足し、文法の laws に挙げる（検査器は変えない）
    for w in ["W0"]: J.append((f"V1b_nodes/{w}", "V1b", lib.syntax_with_nodes(), None, w))
    for w in WORLDS: J.append((f"V1b_law/{w}", "V1b", lib.syntax_with_nodes(), law_file([], ind, f), w))
    return J

def go(j):
    key, copy, sedit, lawtext, w = j
    d = lib.make_copy(key.replace("/", "_"), syntax_edit=sedit)
    r = lib.run_in(d, w, lawtext); r["variant"] = key
    print(key, r["n_errors"], r["by_law"] if r["n_errors"] >= 0 else r["crashed"], flush=True)
    return key, r

if __name__ == "__main__":
    with ThreadPoolExecutor(4) as ex: res = dict(ex.map(go, jobs()))
    (lib.HERE / "results").mkdir(exist_ok=True)
    (lib.HERE / "results" / "summary_a.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
