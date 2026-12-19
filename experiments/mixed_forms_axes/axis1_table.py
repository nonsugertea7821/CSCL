"""（#277 軸 1）性質 P1〜P5 を、変種ごとに、(a) Lean で証明済み (b) 実データで測定済み (c) 仮定 に分けた表を作る。
(a) の定理名は、`exp/mixed-forms` の Lean ファイルを読んで存在を確かめる。(b) の数は、scenarios.json（S0 の行）と、この手順での P5 の測定から読む。
使い方: python3 axis1_table.py <#269 のブランチのルート> <exp/mixed-forms の experiments/mixed_forms> <scenarios.json> <出力 json>"""
import sys, os, re, json, types, collections, difflib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from world import *
ROOT, MF, SC, OUT = sys.argv[1:5]
def thm(fn, name):
    t = open(f"{MF}/lean/{fn}", encoding="utf-8").read()
    assert re.search(r"theorem\s+" + re.escape(name) + r"\b", t), (fn, name)
    return f"{fn}: {name}"
sc = json.load(open(SC))
S0 = {r["variant"][:2]: r for r in sc["rows"] if r["scenario"] == "S0"}

# P5: 元の型検査器（書き換えなし）と、書き換えた型検査器で、橋渡しなしの評価を比べる
sys.path.insert(0, ROOT + "/cscl/bootstrap/type_checker")
spec = types.ModuleType("tc_orig"); path = ROOT + "/cscl/bootstrap/type_checker/type_checker.py"; spec.__file__ = path
sys.modules["tc_orig"] = spec; exec(compile(open(path, encoding="utf-8").read(), path, "exec"), spec.__dict__)
T0 = spec; TT0, O0, _ = T0.build(); V0 = T0.variables(O0)
F0 = T0.Facts(list(TT0.syntax_facts())); ex0, e0 = T0.expand_relation_vars(T0.law_rules(O0), F0, V0); b0 = T0.evaluate(ex0, F0, V0)
Tp, osrc, psrc = load_checker(ROOT); TTp, Op, _ = Tp.build(); Vp = Tp.variables(Op)
wp = World(Tp, Tp.law_rules(Op), list(TTp.syntax_facts()), Vp | {"rel_r"}); Fp, nr, ne, bp, sec = wp.run()
rels = set(F0.by) | set(Fp.by)
same_orig = all(set(F0.by.get(r, ())) == set(Fp.by.get(r, ())) for r in rels)
patch_lines = sc["checker_patch_lines"]
p5 = {"unpatched_violations": len(b0), "patched_violations": len(bp), "derived_sets_equal": same_orig, "relations_compared": len(rels),
      "evaluator_patch_lines_bridging": patch_lines - 1}   # 最後の 1 行は S5 の位置名 mid の読み込み（別の変更理由）

def m(v, k): return S0[v]["check"][k]
table = {
 "P1 違反の集合が、橋渡しの有無で同じ": {
   v: {"class": "b", "text": f"S0 の違反 {m(v,'violations')} 件、橋渡しなしの違反 {S0['V0']['check']['violations']} 件（現行ライブラリ 1 つ）"} for v in ("V1", "V2", "V3", "V4", "V5")},
 "P2 否定を通る循環の本数が 0": {
   "V1": {"class": "a", "text": thm("BridgeLevel.lean", "bridged_no_neg_cycle") + "（写し先の層が同じ範囲）。層の違う範囲は " + thm("BridgeLevel.lean", "bad_has_cycle") + "（循環が入る）"},
   "V2": {"class": "a", "text": thm("BridgeLevel.lean", "bridgedBy_no_neg_cycle") + "（対の層が同じ）"},
   "V3": {"class": "b", "text": f"strata を通した。違反 {m('V3','violations')} 件（個体は評価の前の事実で、規則の頭は元の関係だけ）。Lean の定理なし"},
   "V4": {"class": "b", "text": f"strata を通した。違反 {m('V4','violations')} 件。Lean の定理なし"},
   "V5": {"class": "b", "text": f"strata を通した。違反 {m('V5','violations')} 件（2 段目の読み戻しの規則の頭に導かれる関係を含む）。Lean の定理なし"}},
 "P3 導く文の集合が、橋渡しの有無で同じ": {
   v: {"class": "b", "text": f"S0 で一致 {m(v,'same')}（関係 108 本の導く文）。Lean の定理なし"} for v in ("V1", "V2", "V3", "V4", "V5")},
 "P4 導かれた文の個体化に要る段数": {
   "V1": {"class": "a", "text": thm("SkDepth.lean", "depth_le_one") + "（頭の項の深さ 1 以下。個体は評価の中で導く）"},
   "V2": {"class": "a", "text": thm("SkDepth.lean", "depth_le_one") + "（同上）"},
   "V3": {"class": "c", "text": "導かれた文は手で書けないので、段数の問いが立たない（範囲は基の関係の文だけ）"},
   "V4": {"class": "c", "text": "範囲は基の関係の文だけで、1 段。導かれた文は範囲の外"},
   "V5": {"class": "a", "text": thm("TwoPass.lean", "one_pass_misses") + "、" + thm("TwoPass.lean", "two_pass_reaches") + "、" + thm("TwoPass.lean", "fixpoint_at_two") + "（小さなモデル）。現行ライブラリは 2 段で一致（測定）"}},
 "P5 型検査器の既存の出力が、実装の変更の前後で同じ": {
   "V1": {"class": "b", "text": f"評価器の書き換え {p5['evaluator_patch_lines_bridging']} 行。橋渡しなしの評価で、書き換え前後の導く文が一致 {p5['derived_sets_equal']}（{p5['relations_compared']} 関係）、違反 {p5['unpatched_violations']} = {p5['patched_violations']}"},
   "V2": {"class": "b", "text": "V1 と同じ書き換え"},
   "V3": {"class": "b", "text": "評価器の書き換え 0 行（個体と読み戻しの規則はライブラリの文と法則）"},
   "V4": {"class": "b", "text": "評価器の書き換え 0 行（前処理は評価の外）"},
   "V5": {"class": "b", "text": "評価器の書き換え 0 行（前処理は評価の外、評価を 2 回呼ぶ）"}},
}
counts = {v: collections.Counter(table[p][v]["class"] for p in table) for v in ("V1", "V2", "V3", "V4", "V5")}
json.dump({"table": table, "counts": {v: dict(c) for v, c in counts.items()}, "p5": p5}, open(OUT, "w"), ensure_ascii=False, indent=1)
for v, c in counts.items(): print(v, dict(c))
print(p5)
