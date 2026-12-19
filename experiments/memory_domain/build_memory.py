"""records.py から cscl/library/memory/memory.yaml の individuals と facts を書く（nodes は手書きの部分を保つ）。"""
import sys, yaml
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from records import RECORDS
root = Path(__file__).resolve().parents[2]
p = root / "cscl/library/memory/memory.yaml"
d = yaml.safe_load(open(p, encoding="utf-8"))
inds = {"memory": {"is": "domain", "display": "記憶"}}
facts = [x for x in d["facts"] if x["is"] == "v_use"]
for kind, rid, disp, text, refs in RECORDS:
    inds[rid] = {"is": kind, "display": disp, "val": {"text": text}}
    for r in refs:
        facts.append({"is": "v_refer", "from": rid, "to": r})
# 法則: 参照の連鎖で着く関係と、決定は根に着くという要求
inds["mem_r_reach"] = {"is": "law_relation", "display": "参照の連鎖で着く"}
inds["mem_reach_direct"] = {"is": "law_rule", "display": "述べる先に着く"}
inds["mem_reach_step"] = {"is": "law_rule", "display": "述べる先から着く先にも着く"}
inds["mem_decision_reaches_root"] = {"is": "law_rule", "display": "決定は、根に着く"}
A, V, R = "v_assume", "v_derive", "v_require"
def atom(is_, f, t=None):
    a = {"is": is_, "from": f}
    if t is not None:
        a["to"] = t
    return a
def fact(var, a, b):
    """領域の事実 {is: v_refer, from: a, to: b} は、法則の世界では fact_verb・fact_from・fact_to の 3 文（事実を個体とする形）"""
    return [atom("fact_verb", var, "syntax.v_refer"), atom("fact_from", var, a), atom("fact_to", var, b)]
facts += [{"is": A, "from": "mem_reach_direct", "to": x} for x in fact("var3", "var1", "var2")]
facts += [{"is": V, "from": "mem_reach_direct", "to": atom("mem_r_reach", "var1", "var2")}]
facts += [{"is": A, "from": "mem_reach_step", "to": x} for x in fact("var4", "var1", "var3")]
facts += [
    {"is": A, "from": "mem_reach_step", "to": atom("mem_r_reach", "var3", "var2")},
    {"is": V, "from": "mem_reach_step", "to": atom("mem_r_reach", "var1", "var2")},
    {"is": A, "from": "mem_decision_reaches_root", "to": atom("r_ind_kind", "var1", "m_decision")},
    {"is": R, "from": "mem_decision_reaches_root", "to": atom("mem_r_reach", "var1", "mem_r_root")},
]
d["individuals"], d["facts"] = inds, facts
yaml.safe_dump(d, open(p, "w", encoding="utf-8"), allow_unicode=True, sort_keys=False, width=200)
print(len(inds) - 1, "records,", len(facts) - 3, "refs")
