"""strata（層の割り当て）の回帰検査。否定・個数の限定を通る循環は、規則の並びによらず検出する。
使い方: python cscl/bootstrap/type_checker/test_strata.py"""
import itertools, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import type_checker as T


def A(r, neg=False, cnt=False):
    d = {"is": r, "from": "a", "to": "b"}
    if neg:
        d["neg"] = True
    if cnt:
        d["at"] = {"count": 1}
    return d


def R(head, *body):
    return ("r_" + head, {"kind": "law_rule", "assume": list(body), "derive": [A(head)], "require": []})


fails = []
# 否定を通る循環（r4 -否定→ r5 → r2 → r4）。並びを全部試す（以前は、並びによって通っていた）
cyc = [R("r4", A("p"), A("r5", neg=True)), R("r5", A("r2")), R("r2", A("r4"))]
for perm in itertools.permutations(cyc):
    _, bad = T.strata(list(perm))
    if not bad:
        fails.append(f"否定を通る循環が通った: {[x[0] for x in perm]}")
# 個数の限定を通る循環
cnt = [R("r4", A("p"), A("r5", cnt=True)), R("r5", A("r2")), R("r2", A("r4"))]
for perm in itertools.permutations(cnt):
    _, bad = T.strata(list(perm))
    if not bad:
        fails.append(f"個数の限定を通る循環が通った: {[x[0] for x in perm]}")
# 層別できる（否定が循環の外）。並びによらず通り、層は否定の先が後
ok = [R("r4", A("p"), A("r5", neg=True)), R("r5", A("r2")), R("r2", A("p"))]
for perm in itertools.permutations(ok):
    st, bad = T.strata(list(perm))
    if bad or not st["r4"] > st["r5"] >= st["r2"]:
        fails.append(f"層別できるものが通らない、または層が違う: {[x[0] for x in perm]} {st} {bad}")

# 頭の層が違う規則（issue #32）: 頭ごとに層を見て当てる。
# rule_x: p → h1, h2。h2 は、別の規則（t が偽 → h2）で層 1 に置かれる。以前は、rule_x が黙って無視された。
def X(lid, assume, derive, require=()):
    return (lid, {"kind": "law_rule", "assume": assume, "derive": derive, "require": list(require)})


def P(r, a="a", b="b"):
    return {"is": r, "from": a, "to": b}


multi = [X("rule_t", [P("p")], [P("t")]),
         X("rule_h2", [{"is": "t", "from": "a", "to": "b", "neg": True}], [P("h2")]),
         X("rule_x", [P("p")], [P("h1"), P("h2")]),
         X("need_h1", [P("p")], [], [P("h1")]),
         X("need_h2", [P("p")], [], [P("h2")])]
st, bad = T.strata(multi)
if bad or st["h1"] != 0 or st["h2"] != 1:
    fails.append(f"頭の層が違う規則の層が想定と違う: {st} {bad}")
else:
    left = T.evaluate(multi, T.Facts([("p", ("c", "d"))]), {"a", "b"})
    names = sorted({lid for lid, _, _ in left})
    if names:
        fails.append(f"頭の層が違う規則の頭が導かれていない（求める文が成り立たない法則: {names}）")
if fails:
    print("strata の検査に失敗:", *fails, sep="\n - ")
    sys.exit(1)
print("strata の検査に成功: 否定・個数の限定を通る循環を、規則の並びによらず検出する。頭の層が違う規則は、頭ごとに当てる")
