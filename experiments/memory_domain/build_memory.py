"""records.py の記録（種類, 識別子, 参照先）を、cscl/library/memory/memory.yaml に反映する。
記録の個体は {is: 種類} だけ（自然言語を持たない）。記録の v_refer の事実は、records.py の参照先で置き換える。
nodes と、記録でない個体（法則・関係）と、その事実は、手で書いた部分として保つ。"""
import sys, yaml
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from records import RECORDS
root = Path(__file__).resolve().parents[2]
p = root / "cscl/library/memory/memory.yaml"
d = yaml.safe_load(open(p, encoding="utf-8"))
ids = {rid for _, rid, _ in RECORDS}
inds = {k: v for k, v in d["individuals"].items() if k not in ids}
for kind, rid, refs in RECORDS:
    inds[rid] = {"is": kind}
facts = [f for f in d["facts"] if not (str(f.get("is")) == "v_refer" and f.get("from") in ids)]
for kind, rid, refs in RECORDS:
    facts += [{"is": "v_refer", "from": rid, "to": r} for r in refs]
d["individuals"], d["facts"] = inds, facts
yaml.safe_dump(d, open(p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
print(len(ids), "records,", sum(len(r) for _, _, r in RECORDS), "refs")
