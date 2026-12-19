"""classify.py の検査: 柱に割り当てていない領域を 1 つ足すと、unmapped に出る（全域性の検査が働く）。"""
import sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
import classify

rows, un = classify.count()
assert un == [], f"今のライブラリに未割り当ての領域: {un}"
assert sum(r[2] for r in rows) > 0, "ノードが 0 個"
with tempfile.TemporaryDirectory() as t:
    (Path(t) / "syntax").mkdir(); (Path(t) / "syntax" / "a.yaml").write_text("nodes: {x: {}}\nindividuals: {}\n", encoding="utf-8")
    (Path(t) / "newdomain").mkdir(); (Path(t) / "newdomain" / "b.yaml").write_text("nodes: {y: {}}\nindividuals: {}\n", encoding="utf-8")
    rows, un = classify.count(t)
    assert un == ["newdomain"], un
print("classify: ok")
