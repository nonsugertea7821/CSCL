import sys, json
sys.path.insert(0, ".")
import run_c as R
from run_c import *
def one(key, pre, extra_f=()):
    ind = [f"  g: {{is: law_rule, display: g}}"]
    f = rule("g", pre, [SAME])
    lt = law_file2(R.NODES_D, ind, f)
    dom_ind = ["  dkey: {is: magnitude, display: 区別の宣言}"]
    dom_f = ["  - {is: v_key_by, from: dkey, to: syntax.v_refer}", "  - {is: v_use, from: dax, to: daxlaw}"]
    return R.go((key, (None, lt, "W1", (dom_ind, dom_f))))[1]
FA = R.fact_atoms
one("T1_const_verb", FA("var6","syntax.v_refer","var1","var3")+FA("var7","syntax.v_refer","var2","var3"))
one("T2_var_verb_no_decl", FA("var6","var10","var1","var3")+FA("var7","var10","var2","var3"))
one("T3_decl_const_d", [A("v_key_by","dkey","var10")]+FA("var6","var10","var1","var3")+FA("var7","var10","var2","var3"))
one("T4_decl_var_d", [A("v_key_by","var9","var10")]+FA("var6","var10","var1","var3")+FA("var7","var10","var2","var3"))
