"""現行ライブラリ（#269 のブランチ）で、F の形（事実の個体 sk(r, x, y)）を持つ橋渡しの規則を足した混在を、型検査器の評価で実行する。
型検査器を、メモリ上で次の 2 点だけ直して使う（リポジトリのファイルは変えない）:
 (1) evaluate の頭の項に、タプル（関数の項）を書ける。(2) expand_relation_vars が、関係の変数を、原子の引数（入れ子のタプルの中も）でも定数に置き換える。"""
import sys, time, types, collections, re
ROOT = sys.argv[1]
src = open(ROOT + "/cscl/bootstrap/type_checker/type_checker.py", encoding="utf-8").read()
old = 'heads = lambda cs, b, outs: [(rel, tuple(b.get(a, a) if a in V else a for a in args)) for rel, args in outs]'
assert old in src
src = src.replace(old, '''def _sub(a, b):
            if isinstance(a, tuple): return tuple(_sub(x, b) for x in a)
            return b.get(a, a) if a in V else a
        heads = lambda cs, b, outs: [(rel, tuple(_sub(a, b) for a in args)) for rel, args in outs]''')
old = 'sub = lambda f: {**f, "is": short(b[f["is"]])} if f.get("is") in relvars else f'
assert old in src
src = src.replace(old, '''def _ra(a):
                if isinstance(a, tuple): return tuple(_ra(x) for x in a)
                return short(b[a]) if a in relvars else a
            sub = lambda f: {**{k: (_ra(v) if k in ("from", "to") else v) for k, v in f.items()}, **({"is": short(b[f["is"]])} if f.get("is") in relvars else {})}''')
old = 'and any(a in relvars for a in atom(f)[2])]'
assert old in src
src = src.replace(old, 'and any(a in relvars for a in atom(f)[2]) and atom(f)[1] not in heads]   # 導かれる関係の原子は、宣言の前提にしない（実験での直し）')
sys.path.insert(0, ROOT + "/cscl/bootstrap/type_checker")
T = types.ModuleType("tc_patched"); T.__file__ = ROOT + "/cscl/bootstrap/type_checker/type_checker.py"
sys.modules["tc_patched"] = T; exec(compile(src, T.__file__, "exec"), T.__dict__)
TT, O, Dm = T.build(); V = T.variables(O) | {"rel_r"}
base_laws = T.law_rules(O); facts0 = list(TT.syntax_facts())
ar = collections.defaultdict(set)
for _, l in base_laws:
    for k in ("assume", "derive", "require"):
        for f in l[k]:
            n, r, a = T.atom(f)
            if r and r not in V and r != "same": ar[r].add(len(a))
for rel, xs in facts0: ar[rel].add(len(xs))
rels2 = sorted(r for r, a in ar.items() if 2 in a); rels1 = sorted(r for r, a in ar.items() if 1 in a)
def A(r, *a, neg=False):
    d = {"is": r, "from": a[0]}
    if len(a) > 1: d["to"] = a[1]
    if neg: d["neg"] = True
    return d
SK2 = ("sk", "rel_r", "var1", "var2"); SK1 = ("sk", "rel_r", "var1")
BR = [("br_rf2", {"kind": "law_rule", "assume": [A("bridged2", "rel_r"), A("rel_r", "var1", "var2")], "derive": [A("bf_verb", SK2, "rel_r"), A("bf_from", SK2, "var1"), A("bf_to", SK2, "var2")], "require": []}),
      ("br_fr2", {"kind": "law_rule", "assume": [A("bf_verb", "var3", "rel_r"), A("bf_from", "var3", "var1"), A("bf_to", "var3", "var2"), A("bridged2", "rel_r")], "derive": [A("rel_r", "var1", "var2")], "require": []}),
      ("br_rf1", {"kind": "law_rule", "assume": [A("bridged1", "rel_r"), A("rel_r", "var1")], "derive": [A("bf_verb", SK1, "rel_r"), A("bf_from", SK1, "var1")], "require": []}),
      ("br_fr1", {"kind": "law_rule", "assume": [A("bf_verb", "var3", "rel_r"), A("bf_from", "var3", "var1"), A("bridged1", "rel_r")], "derive": [A("rel_r", "var1")], "require": []}),
      ("claim", {"kind": "law_rule", "assume": [A("bf_verb", "var3", "var4")], "derive": [A("bf_stated", "var3")], "require": []})]
def run(name, b2, b1):
    F = T.Facts(facts0 + [("bridged2", (r,)) for r in b2] + [("bridged1", (r,)) for r in b1])
    rules = base_laws + (BR if (b2 or b1) else [])
    ex, errs = T.expand_relation_vars(rules, F, V | {"var3", "var4"})
    t = time.time(); bad = T.evaluate(ex, F, V | {"var3", "var4"}); sec = time.time() - t
    if errs: print("  誤り:", [(e[0], e[2][:60]) for e in errs[:4]])
    if bad: print('  違反の例:', [str(b)[:200] for b in list(bad)[:3]])
    return F, len(ex), len(errs), len(bad), sec
F0, nr0, e0, bad0, s0 = run("なし", [], [])
orig = {r: set(F0.by.get(r, ())) for r in set(rels1) | set(rels2)}
print(f"橋渡しなし: 規則 {nr0}、導く文 {sum(len(v) for v in F0.by.values())}、違反 {bad0}、評価 {s0:.2f} 秒")
level = None
import json
def levels():
    base_ex, _ = T.expand_relation_vars(base_laws, T.Facts(facts0), V)
    lv = collections.defaultdict(int)
    for _ in range(400):
        ch = False
        for _, l in base_ex:
            for h in l["derive"]:
                hr = T.atom(h)[1]
                for p in l["assume"]:
                    n, r, _a = T.atom(p)
                    need = lv[r] + (1 if (n or T.counted(p)) else 0)
                    if need > lv[hr]: lv[hr] = need; ch = True
        if not ch: break
    return lv
lv = levels()
sets = {"r_ancestor 1 関係": (["r_ancestor"], []),
        "層 0 の全関係": ([r for r in rels2 if lv[r] == 0], [r for r in rels1 if lv[r] == 0]),
        "層 1 の全関係": ([r for r in rels2 if lv[r] == 1], [r for r in rels1 if lv[r] == 1]),
        "層 0 と層 1": ([r for r in rels2 if lv[r] <= 1], [r for r in rels1 if lv[r] <= 1])}
only = sys.argv[2] if len(sys.argv) > 2 else None
for name, (b2, b1) in sets.items():
    if only and only not in name: continue
    F, nr, ne, nbad, sec = run(name, b2, b1)
    same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
    nfact = len(F.by.get("bf_verb", ())); nst = len(F.by.get("bf_stated", ()))
    # bridged の関係の閉包が、事実の個体に 1 対 1 で写っているか
    want = sum(len(orig[r]) for r in b2 + b1)
    print(f"{name}: 橋渡し {len(b2)+len(b1)} 関係、規則 {nr}、誤り {ne}、違反 {nbad}、元の関係の導く文が一致 {same}、事実の個体 {nfact}（橋渡しした関係の文の数 {want}）、stated {nst}、評価 {sec:.2f} 秒（{sec/s0:.2f} 倍）")
    if only:
        diff = [(r, len(orig[r]), len(F.by.get(r, ()))) for r in orig if set(F.by.get(r, ())) != orig[r]]
        print("  差のある関係:", diff[:8])
        print("  fact_verb の例:", list(F.by.get("bf_verb", ()))[:2], len(F.by.get("bf_verb", ())), "r_ancestor 文", len(orig.get("r_ancestor", ())))
