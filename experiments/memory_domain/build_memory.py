"""records.py の記録（種類, 識別子, 参照先）を、cscl/library/memory/memory.yaml に反映する。
記録の個体は {is: 種類} だけ（自然言語を持たない）。記録の v_refer の事実は、records.py の参照先で置き換える。
nodes と、記録でない個体（法則・関係）と、その事実は、手で書いた部分として保つ。"""
import sys, yaml
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from records import RECORDS, VALS
root = Path(__file__).resolve().parents[2]
p = root / "cscl/library/memory/memory.yaml"
d = yaml.safe_load(open(p, encoding="utf-8"))
B = 8   # 畳み込みの幅（experiments/memory_index の案 A）


def folds(records):
    """種類ごとに作成順に B 件ずつ畳み込み、最上位が B 件以下になるまで繰り返す。戻り値: [(畳み込みの識別子, [子])]。畳み込みの識別子は mem_f_<種類>_<連番>。"""
    out = []
    for kd in dict.fromkeys(k for k, _, _ in records):
        level = [r for k, r, _ in records if k == kd]
        n = 0
        while len(level) > B:
            nxt = []
            for i in range(0, len(level), B):
                key = f"mem_f_{kd[2:]}_{n}"
                n += 1
                out.append((key, level[i:i + B]))
                nxt.append(key)
            level = nxt
    return out


FOLDS = folds(RECORDS)
fold_ids = {k for k, _ in FOLDS}
ids = {rid for _, rid, _ in RECORDS} | fold_ids
inds = {k: v for k, v in d["individuals"].items() if k not in ids}
for kind, rid, refs in RECORDS:
    inds[rid] = {"is": kind, **({"val": VALS[rid]} if rid in VALS else {})}
for k, _ in FOLDS:
    inds[k] = {"is": "m_record"}
facts = [f for f in d["facts"] if not (str(f.get("is")) in ("v_refer", "v_fold") and f.get("from") in ids)]
for kind, rid, refs in RECORDS:
    facts += [{"is": "v_refer", "from": rid, "to": r} for r in refs]
for k, ch in FOLDS:
    facts += [{"is": "v_fold", "from": k, "to": c} for c in ch]
d["individuals"], d["facts"] = inds, facts
yaml.safe_dump(d, open(p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
print(len(ids) - len(fold_ids), "records,", len(FOLDS), "folds,", sum(len(r) for _, _, r in RECORDS), "refs")
