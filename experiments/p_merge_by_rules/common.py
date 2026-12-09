"""実験P の共通部分: test_sig_class.py と同じ別名の世界を作り、基礎の関係の文（syntax_facts）と構造の文を得る。"""
import copy
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
os.environ["CSCL_CONFIG"] = "cscl.sig_class.yaml"
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
_argv, sys.argv = sys.argv, sys.argv[:1]
import type_checker as tc  # noqa: E402
sys.argv = _argv

T, O, _ = tc.build()
assert not tc.errors, tc.errors[:3]
V = tc.variables(O)
STRUCT_RULES = tc.law_rules(O)
N0 = {k: v for k, v in T.N.items()}
SUF = "_alias"


def with_aliases(stage):
    """test_sig_class.py と同じ手順（実験P の事前登録の「世界」）。"""
    N = copy.deepcopy(N0)
    verbs = {k for k in N if k.split(".")[-1].startswith("v_")}
    xs = [k for k, v in N0.items() if isinstance(v.get("mod"), list) and any(isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in verbs for m in v["mod"])]
    if stage == "base":
        return N, []
    used = sorted({m["of"][0] for x in xs for m in N0[x]["mod"] if isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in verbs})
    alias = []
    if stage == "d1":
        for v in used:
            N[v + SUF] = copy.deepcopy(N0[v]); N[v + SUF]["display"] = str(N0[v].get("display")) + "（別名）"
            alias.append((v, v + SUF))
    for x in xs:
        a = copy.deepcopy(N0[x]); a["display"] = str(N0[x].get("display")) + "（別名）"
        if stage == "d1":
            for m in a["mod"]:
                if isinstance(m, dict) and isinstance(m.get("of"), list) and m["of"][0] in used:
                    m["of"] = [m["of"][0] + SUF, *m["of"][1:]]
        N[x + SUF] = a
        alias.append((x, x + SUF))
    return N, alias


def base_facts(N):
    """syntax_facts のうち、引数が2つの関係の文。N を差し替えた体系の写しで求める。"""
    T2 = copy.copy(T)
    T2.N = N
    # 構造の側の文（sc_*、sig_class）は、基礎の関係に含めない（置換した見方の入力は、構造の類 sc_cc_4 と基礎の関係）
    return [(r, xs) for r, xs in T2.syntax_facts() if len(xs) == 2 and not r.startswith("sc_") and r != "sig_class"]
