"""（追加 2）人の指摘（最小不動点は公理のイメージに近い。基礎の関係はそれでは）を調べる。
法則の本体（前提）が読む関係で、法則を 2 つに分ける。自己だけを読む法則: 前提の関係が、結論の関係 1 つだけ（例: part の推移律）。他を読む法則: 前提に、結論と別の関係がある。
関係ごとに、自己だけを読む法則の数と、他を読む法則の数を数え、宣言された基礎の関係（base 節）と交差させる。
使い方: python3 base_axiom.py <ライブラリのルート> <出力 JSON>"""
import sys, json, collections
ROOT, OUT = sys.argv[1], sys.argv[2]
sys.argv = ["finiteness.py", ROOT, "/dev/null"]
src = open(__file__.replace("base_axiom.py", "finiteness.py"), encoding="utf-8").read().replace("json.dump(res, open(OUT", "#").replace("print(json.dumps(res, ensure_ascii=False, indent=1))", "")
g = {"__file__": __file__.replace("base_axiom.py", "finiteness.py")}
exec(compile(src, "finiteness.py", "exec"), g)
laws_of, heads, declared_base, klass, where = g["laws_of"], g["heads"], g["declared_base"], g["klass"], g["where"]
rows = {}
for r in sorted(heads):
    selfl = sum(1 for b in laws_of[r] if {p for p, _ in b} == {r})
    oth = sum(1 for b in laws_of[r] if {p for p, _ in b} != {r})
    rows[r] = {"自己だけを読む法則": selfl, "他を読む法則": oth, "基礎の関係（宣言）": r in declared_base, "分類": klass(r), "宣言の形": where(r)}
cnt = collections.Counter()
for r, v in rows.items():
    key = ("自己だけを読む法則あり" if v["自己だけを読む法則"] else "自己だけを読む法則なし", "他を読む法則あり" if v["他を読む法則"] else "他を読む法則なし", "宣言された基礎の関係" if v["基礎の関係（宣言）"] else "基礎の関係として宣言されていない")
    cnt[key] += 1
res = {"導かれる関係の数": len(rows),
       "交差": {" / ".join(k): n for k, n in sorted(cnt.items())},
       "自己だけを読む法則を持つ関係": {r: v for r, v in rows.items() if v["自己だけを読む法則"]},
       "宣言された基礎の関係で、導かれる関係": {r: v for r, v in rows.items() if v["基礎の関係（宣言）"]},
       "宣言された基礎の関係（導く法則が無い）": sorted(b for b in declared_base if b not in heads)}
json.dump(res, open(OUT, "w"), ensure_ascii=False, indent=1); print(json.dumps(res, ensure_ascii=False, indent=1))
