# #163 の複製（複製元: exp/law-status の experiments/law_status/ 。さらに複製元は exp/law-differentiation）
"""#154 の run_b.py から複製した検査器の変更（2か所）。複製元: exp/law-differentiation の experiments/law_differentiation/run_b.py"""
OLD1 = """            if set(G.get(sect) or []) != ws:
"""
NEW1 = """            if not (ws <= set(G.get(sect) or []) if sect == "laws" else set(G.get(sect) or []) == ws):   # 変更 (1): laws は、型検査が名前で読む語を含めば足りる
"""
OLD2 = """    O["laws"] = {i: {"kind": short(x["is"]), "display":"""
NEW2 = """    def _root(k, hops=0):   # 変更 (2): extends をたどって law_rule・law_given に着く概念まで、法則の種類として許す
        n = O["nodes"].get(k) or {}
        s = short(k)
        if s in ("law_rule", "law_given") or hops > 20 or not n.get("extends"):
            return s
        return _root(n["extends"], hops + 1)
    O["laws"] = {i: {"kind": _root(x["is"]), "display":"""
OLD3 = """    kinds = set((O.get("grammar") or {}).get("laws") or [])"""


def patch_checker(t):
    for o, n in [(OLD1, NEW1), (OLD2, NEW2)]:
        assert t.count(o) == 1, o
        t = t.replace(o, n)
    return t


