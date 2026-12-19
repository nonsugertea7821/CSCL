"""scenarios.json と axis1.json から、軸ごとの表（markdown の断片）と summary.json を作る。
使い方: python3 summarize.py <results のディレクトリ>"""
import sys, json, collections
R = sys.argv[1]
J = json.load(open(R + "/scenarios.json")); A1 = json.load(open(R + "/axis1.json"))
rows = [r for r in J["rows"] if "variant" in r]
SC = ["S1", "S2", "S3", "S4a", "S4b", "S5"]; VS = ["V0", "V1", "V2", "V3", "V4", "V5"]
by = {(r["scenario"], r["variant"][:2]): r for r in rows}
out = []
def line(*c): out.append("| " + " | ".join(str(x) for x in c) + " |")
out.append("### 軸 2: 変更シナリオごとの、案が足す手書きの行（+追加 −削除）。括弧は触るファイルの数（シナリオ自体の行を含む）")
line("シナリオ", "シナリオ自体の行", "V1 案1 共有", "V2 案1 層ごと", "V3 案2", "V4 案3 1段", "V5 案3 2段"); line(*["---"] * 7)
for s in SC:
    b = by[(s, "V1")]; cells = []
    for v in VS[1:]:
        r = by[(s, v)]; cells.append(f"+{r['added']} −{r['removed']}（{len(r['reasons'])}）" + (f" ※{r['note']}" if r["note"] else ""))
    line(s, b["baseline_added"], *cells)
out.append("")
out.append("### 軸 2: 検査の結果（シナリオ後の状態を、案ごとに評価。違反の数 / 導く文の一致 / 個体の数 / 基準との時間の比）")
line("シナリオ", *VS); line(*["---"] * 7)
for s in SC:
    cells = []
    for v in VS:
        c = by[(s, v)]["check"]; cells.append(f"{c['violations']} / {'一致' if c['same'] else '集合が異なる'} / {c['individuals']:,} / {c['ratio']}")
    line(s, *cells)
out.append("")
out.append("### 軸 2: 変更理由の混在（1 つのファイルが、S1〜S5 のうち 2 種類以上の変更理由を受けた数）")
mix = {}
for v in VS:
    fr = collections.defaultdict(set)
    for s in SC:
        for f, rs in by[(s, v)]["reasons"].items(): fr[f] |= set(rs)
    mix[v] = {f: sorted(x) for f, x in fr.items() if len(x) >= 2}
line("案", "混在したファイル数", "ファイルと理由"); line("---", "---", "---")
for v in VS: line(v, len(mix[v]), "; ".join(f"{f.split('/')[-1]}: {'・'.join(x)}" for f, x in mix[v].items()))
out.append("")
out.append("### 軸 2: 層が上がるシナリオ（S4）で、宣言を直さなかった場合の検査")
st = {r["scenario"]: r for r in J["rows"] if "stale" in r}
line("シナリオ", "R", "否定の前提 q", "R の下流", "層が上がる関係", "V1", "V2", "V3", "V4", "V5"); line(*["---"] * 10)
for s, r in st.items():
    line(s, r["R"], r["q"], r["downstream"], r["moved_n"], *[f"違反 {r['stale'][k]['violations']}・{'一致' if r['stale'][k]['same'] else '集合が異なる'}" for k in ("V1", "V2", "V3", "V4", "V5")])
out.append("")
out.append("### 軸 3: 実行可能性（現行ライブラリ S0、基準 = 橋渡しなしの評価）")
line("案", "個体の数", "規則（展開後）", "評価の比", "違反", "評価器の書き換え"); line(*["---"] * 6)
for v in VS[1:]:
    c = by[("S0", v)]["check"]; line(v, f"{c['individuals']:,}", c["rules"], c["ratio"], c["violations"], f"{J['checker_patch_lines'] - 1} 行" if v in ("V1", "V2") else "0 行")
out.append("")
out.append("### 初回の手書き（案を採った直後の行）")
line("案", "宣言などの行", "ファイル数", "共通の規則の行"); line(*["---"] * 4)
for k, v in J["init"].items(): line(k, f"{v['lines']:,}", v["files"], v["infra_lines"])
open(R + "/tables.md", "w").write("\n".join(out) + "\n")
json.dump({"mix": mix, "axis1_counts": A1["counts"]}, open(R + "/summary.json", "w"), ensure_ascii=False, indent=1)
print("\n".join(out))
