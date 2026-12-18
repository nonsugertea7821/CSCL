"""（層ごとに事実の個体の関係を分ける版。real_mixed.py の続き）現行ライブラリ（#269 のブランチ）で、F の形（事実の個体 sk(r, x, y)）を持つ橋渡しの規則を足した混在を、型検査器の評価で実行する。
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

def mkBR(L):
    sk2 = ("sk", "rel_r", "var1", "var2"); sk1 = ("sk", "rel_r", "var1")
    v, f, t, st = (f"bf{L}_{x}" for x in ("verb", "from", "to", "stated"))
    b2, b1 = f"bridged2_{L}", f"bridged1_{L}"
    return [(f"br_rf2_{L}", {"kind": "law_rule", "assume": [A(b2, "rel_r"), A("rel_r", "var1", "var2")], "derive": [A(v, sk2, "rel_r"), A(f, sk2, "var1"), A(t, sk2, "var2")], "require": []}),
      (f"br_fr2_{L}", {"kind": "law_rule", "assume": [A(v, "var3", "rel_r"), A(f, "var3", "var1"), A(t, "var3", "var2"), A(b2, "rel_r")], "derive": [A("rel_r", "var1", "var2")], "require": []}),
      (f"br_rf1_{L}", {"kind": "law_rule", "assume": [A(b1, "rel_r"), A("rel_r", "var1")], "derive": [A(v, sk1, "rel_r"), A(f, sk1, "var1")], "require": []}),
      (f"br_fr1_{L}", {"kind": "law_rule", "assume": [A(v, "var3", "rel_r"), A(f, "var3", "var1"), A(b1, "rel_r")], "derive": [A("rel_r", "var1")], "require": []}),
      (f"claim_{L}", {"kind": "law_rule", "assume": [A(v, "var3", "var4")], "derive": [A(st, "var3")], "require": []})]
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
maxL = max(lv[r] for r in rels1 + rels2)
def run(Ls, split):
    """Ls: 橋渡しする層の集合。split が真なら層ごとに事実の個体の関係を分け、偽なら 1 組を共有する。"""
    facts = list(facts0); rules = list(base_laws)
    for L in Ls:
        K = L if split else 0
        rules += mkBR(K) if (not split and L == Ls[0]) or split else []
        facts += [(f"bridged2_{K}", (r,)) for r in rels2 if lv[r] == L] + [(f"bridged1_{K}", (r,)) for r in rels1 if lv[r] == L]
    F = T.Facts(facts); W = V | {"var3", "var4"}
    ex, errs = T.expand_relation_vars(rules, F, W)
    t = time.time(); bad = T.evaluate(ex, F, W); sec = time.time() - t
    return F, len(ex), len(errs), bad, sec
F0, nr0, e0, bad0, s0 = run([], True)
orig = {r: set(F0.by.get(r, ())) for r in set(rels1) | set(rels2)}
print(f"橋渡しなし: 規則 {nr0}、導く文 {sum(len(v) for v in F0.by.values())}、違反 {len(bad0)}、評価 {s0:.2f} 秒; 層の数 {maxL + 1}")
cases = [("層 0 と層 1、1 組を共有", [0, 1], False), ("層 0 と層 1、層ごとに分ける", [0, 1], True),
         (f"全層、1 組を共有", list(range(maxL + 1)), False), (f"全層、層ごとに分ける", list(range(maxL + 1)), True)]
only = sys.argv[2] if len(sys.argv) > 2 else None
for name, Ls, split in cases:
    if only and only not in name: continue
    F, nr, ne, bad, sec = run(Ls, split)
    same = all(set(F.by.get(r, ())) == orig[r] for r in orig)
    nfact = sum(len(F.by.get(f"bf{L}_verb", ())) for L in range(maxL + 1))
    want = sum(len(orig[r]) for r in rels2 + rels1 if lv[r] in Ls)
    nb = sum(len(F.by.get(f"bridged{k}_{L}", ())) for L in range(maxL + 1) for k in (1, 2))
    print(f"{name}: 橋渡し {nb} 関係、規則 {nr}、誤り {ne}、違反 {len(bad)}、元の関係の導く文が一致 {same}、事実の個体 {nfact}（橋渡しした関係の文の数 {want}）、評価 {sec:.2f} 秒（{sec/s0:.2f} 倍）")
    if bad: print("  違反の種類:", sorted({b[0] for b in bad}))
