"""（案 1 と案 3 の比較版。real_mixed.py の続き）現行ライブラリ（#269 のブランチ）で、F の形（事実の個体 sk(r, x, y)）を持つ橋渡しの規則を足した混在を、型検査器の評価で実行する。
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

def levels():
    base_ex, _ = T.expand_relation_vars(base_laws, T.Facts(facts0), V)
    heads = {T.atom(h)[1] for _, l in base_ex for h in l["derive"]}
    return heads
heads = levels()
DECL = {'incl', 'comp_l', 'comp_m', 'comp_t'}   # 全称法則の宣言の関係は、橋渡しの範囲に入れない
base2 = [r for r in rels2 if r not in heads and r not in DECL]; base1 = [r for r in rels1 if r not in heads]
BRr = [x for x in BR if x[0] in ("br_fr2", "br_fr1", "claim")]
W = V | {"var3", "var4"}
def run(rules, facts):
    F = T.Facts(facts); ex, errs = T.expand_relation_vars(rules, F, W)
    t = time.time(); bad = T.evaluate(ex, F, W); sec = time.time() - t
    if errs: print('  誤り:', [(e[0], str(e[2])[:140]) for e in errs])
    return F, len(ex), len(errs), len(bad), sec
F0, nr0, e0, bad0, s0 = run(base_laws, facts0)
orig = {r: set(F0.by.get(r, ())) for r in set(rels1) | set(rels2)}
print(f"橋渡しなし: 規則 {nr0}、導く文 {sum(len(v) for v in F0.by.values())}、違反 {bad0}、評価 {s0:.2f} 秒。基の関係（規則の頭に出ない）: 2 項 {len(base2)}、1 項 {len(base1)}、導く関係: 2 項 {len(rels2)-len(base2)}、1 項 {len(rels1)-len(base1)}")
decl = [("bridged2", (r,)) for r in base2] + [("bridged1", (r,)) for r in base1]
# 案 1: 規則で個体を導く（頭に関数の項）
F, nr, ne, nb, sec = run(base_laws + BR, facts0 + decl)
same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
print(f"案 1（頭の項、基の関係 {len(decl)} 個）: 規則 {nr}、誤り {ne}、違反 {nb}、一致 {same}、事実の個体 {len(F.by.get('bf_verb', ()))}、評価 {sec:.2f} 秒（{sec/s0:.2f} 倍）")
# 案 3: 読み込みの前処理で個体を作る（基の関係の文は評価の前に全部分かる）
pre = []; stated = set(base2) | set(base1)
for rel, args in facts0:
    if rel in stated:
        i = "sk(" + ",".join([rel] + [str(a) for a in args]) + ")"
        pre.append(("bf_verb", (i, rel))); pre.append(("bf_from", (i, args[0])))
        if len(args) > 1: pre.append(("bf_to", (i, args[1])))
# 前処理は、宣言ごとに、個体から関係の文を読み戻す規則も具体の形で作る（関係の変数は使わない）
fr = [(f"fr_{r}", {"kind": "law_rule", "assume": [A("bf_verb", "var3", r), A("bf_from", "var3", "var1"), A("bf_to", "var3", "var2")], "derive": [A(r, "var1", "var2")], "require": []}) for r in base2]
fr += [(f"fr1_{r}", {"kind": "law_rule", "assume": [A("bf_verb", "var3", r), A("bf_from", "var3", "var1")], "derive": [A(r, "var1")], "require": []}) for r in base1]
claim = [x for x in BR if x[0] == "claim"]
F, nr, ne, nb, sec = run(base_laws + fr + claim, facts0 + pre)
same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
print(f"案 3（前処理、基の関係 {len(decl)} 個）: 前処理で作った事実 {len(pre)}、規則 {nr}、誤り {ne}、違反 {nb}、一致 {same}、事実の個体 {len({p[1][0] for p in pre if p[0] == 'bf_verb'})}、評価 {sec:.2f} 秒（{sec/s0:.2f} 倍）")
# 案 3 の読み戻しの検査: 橋渡しした関係の文を事実から外し、個体だけから文を読み戻して、導く文が一致するか
facts_cut = [f for f in facts0 if f[0] not in stated]
F, nr, ne, nb, sec = run(base_laws + fr + claim, facts_cut + pre)
same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
print(f"案 3 の読み戻し（基の関係の文 {len(facts0) - len(facts_cut)} 件を外し、個体だけから戻す）: 規則 {nr}、誤り {ne}、違反 {nb}、一致 {same}、評価 {sec:.2f} 秒（{sec/s0:.2f} 倍）")
# 案 3 の 2 段（導かれる関係も範囲に入れる）: 1 段目で橋渡しなしに評価し、導かれた文も含めて個体を作り、2 段目で個体から文を読み戻す規則を足して評価する
allr2 = [r for r in rels2 if r not in DECL]; allr1 = list(rels1)
pre2 = []
for r in allr2 + allr1:
    for args in F0.by.get(r, ()):
        i = "sk(" + ",".join([r] + [str(a) for a in args]) + ")"
        pre2.append(("bf_verb", (i, r))); pre2.append(("bf_from", (i, args[0])))
        if len(args) > 1: pre2.append(("bf_to", (i, args[1])))
fr2 = [(f"fr_{r}", {"kind": "law_rule", "assume": [A("bf_verb", "var3", r), A("bf_from", "var3", "var1"), A("bf_to", "var3", "var2")], "derive": [A(r, "var1", "var2")], "require": []}) for r in allr2]
fr2 += [(f"fr1_{r}", {"kind": "law_rule", "assume": [A("bf_verb", "var3", r), A("bf_from", "var3", "var1")], "derive": [A(r, "var1")], "require": []}) for r in allr1]
F, nr, ne, nb, sec = run(base_laws + fr2 + claim, facts0 + pre2)
same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
nind = len({p[1][0] for p in pre2 if p[0] == "bf_verb"})
print(f"案 3 の 2 段（全 {len(allr2) + len(allr1)} 関係、導かれる関係を含む）: 1 段目 {s0:.2f} 秒、個体 {nind}、規則 {nr}、誤り {ne}、違反 {nb}、2 段目の導く文が 1 段目と一致 {same}、2 段目 {sec:.2f} 秒（合計 {s0 + sec:.2f} 秒、{(s0 + sec) / s0:.2f} 倍）")
