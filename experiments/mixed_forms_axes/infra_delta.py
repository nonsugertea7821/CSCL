"""S5（位置 mid を足す）で、案 1 の橋渡しの規則（共通部）が増える行数。scenarios.py の hand() は宣言の行だけを数えるので、共通部の増分をここで数える。"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from world import bridging_rules, law_lines
def n(L, ars): return sum(len(law_lines(nm, l)) for nm, l in bridging_rules(L, ars))
J = json.load(open(sys.argv[1] + "/scenarios.json"))
out = {"V1_before": n(0, {1, 2}), "V1_after": n(0, {1, 2, 3}), "V1_check": J["infra"]["V1"]}
out["V1_delta"] = out["V1_after"] - out["V1_before"]
# V2: 層 0 の橋渡しの規則に 3 項が加わる。ほかの層は変わらない
out["V2_delta_layer0"] = n(0, {1, 2, 3}) - n(0, {1, 2})
out["V2_check"] = J["infra"]["V2"]
json.dump(out, open(sys.argv[1] + "/infra_delta.json", "w"), indent=1); print(out)
