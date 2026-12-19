"""（#277 追加 1）案を採ったあとの体系の構造の図表。全称と一例の形（左: 全称、右: 実ライブラリの 1 例）。
実線の枠 = ライブラリに書かれた文、破線の枠 = 導かれる（生成される）文。書き手（人・AI・プログラム）は区別しない（README 追加 2）。値は results/scenarios.json（scenarios.py の出力）から読む。
使い方: ページ生成（gen3.py）が add(FIG, Panel, figure, OY, J) を呼ぶ。"""

def flow(Panel, figure, OY, h, label, rows):
    """rows: [(種類, 全称の枠の文字, 全称の注, 一例の枠の文字, 一例の注)]。種類 hand / gen / eval / out。"""
    u, e = Panel(0, OY), Panel(500, OY)
    cls = {"hand": "n c1", "gen": "n c2 gen", "eval": "n", "out": "n c3"}
    for p, (ti, ni) in ((u, (1, 2)), (e, (3, 4))):
        for i, r in enumerate(rows):
            y = 36 + i * 60
            p.node(f"r{i}", 105, y, r[ti], w=200, cls=cls[r[0]], mono=False)
            p.text(225, y + 4, r[ni], "t small")
        for i in range(len(rows) - 1):
            p.edge(f"r{i}", f"r{i+1}", "", "ink" if rows[i + 1][0] != "gen" else "c2", derived=rows[i + 1][0] == "gen")
    return figure(h, label, [u, e])

def n(x): return f"{x:,}"

def add(FIG, Panel, figure, OY, J):
    init = J["init"]; infra = J["infra"]
    s0 = {r["variant"][:2]: r["check"] for r in J["rows"] if r["scenario"] == "S0"}
    H = lambda k: 36 * 0 + 60 * k + 40
    FIG["F15"] = flow(Panel, figure, OY, H(5), "案 1（共有）の構成。宣言と橋渡しの規則が書かれ、評価器が頭の関数の項で事実の個体を導く。",
        [("hand", "宣言 bridged(r)", "関係ごとに 1 行", "bridged2(r_ancestor) など", f"{init['V1 案1 共有']['lines']} 行・{init['V1 案1 共有']['files']} ファイル"),
         ("hand", "橋渡しの規則", "1 度だけ。双方向と主張の規則", "br_rf2 など 5 本", f"{infra['V1']} 行"),
         ("eval", "評価器（頭に関数の項）", "評価器の書き換えが要る", "type_checker の 3 点", f"{J['checker_patch_lines'] - 1} 行"),
         ("gen", "事実の個体 sk(r, x, y)", "評価の中で導かれる", "sk(r_ancestor, j_be, v_transfer)", f"{n(s0['V1']['individuals'])} 個体"),
         ("out", "導く文・違反", "基準と同じ集合", "導く文は一致、違反 0", f"評価 {s0['V1']['ratio']} 倍")])
    FIG["F16"] = flow(Panel, figure, OY, H(5), "案 1（層ごと）の構成。宣言は層を添えて書き、橋渡しの規則は層ごとの組になる。",
        [("hand", "宣言 bridged(r)ₗ", "関係と層（L）を書く", "bridged2_1(r_ancestor) など", f"{init['V2 案1 層ごと']['lines']} 行・{init['V2 案1 層ごと']['files']} ファイル"),
         ("hand", "層ごとの橋渡しの規則", "層の数だけ複製", "層 0〜3 の 4 組", f"{infra['V2']} 行"),
         ("eval", "評価器（頭に関数の項）", "案 1 と同じ書き換え", "type_checker の 3 点", f"{J['checker_patch_lines'] - 1} 行"),
         ("gen", "事実の個体（層ごとの関係）", "bf_L の関係に導かれる", "bf0〜bf3_verb", f"{n(s0['V2']['individuals'])} 個体"),
         ("out", "導く文・違反", "基準と同じ集合", "導く文は一致、違反 0", f"評価 {s0['V2']['ratio']} 倍")])
    FIG["F17"] = flow(Panel, figure, OY, H(4), "案 2 の構成。事実の個体が文として書かれ、読み戻しの規則が関係ごとに書かれる。評価器は変えない。",
        [("hand", "事実の個体の文", "書かれた文 1 つにつき 3 行", "bf0_verb・bf0_from・bf0_to", f"{n(init['V3 案2']['lines'])} 行（読み戻しの規則を含む）"),
         ("hand", "読み戻しの規則", "基の関係ごとに 1 本", "fr_extends など 39 本", "1 本 5 行"),
         ("eval", "評価器（現行のまま）", "個体は通常の文", "type_checker そのまま", "書き換え 0 行"),
         ("out", "導く文・違反", "基の関係の文だけ", "基の関係 39 の文だけ", f"一致、違反 0、評価 {s0['V3']['ratio']} 倍")])
    FIG["F18"] = flow(Panel, figure, OY, H(5), "案 3（1 段）の構成。書かれるのは宣言だけで、前処理が事実の個体と読み戻しの規則を作る。",
        [("hand", "宣言 bridged(r)", "基の関係ごとに 1 行", "bridged2(extends) など", f"{init['V4 案3 1段']['lines']} 行・{init['V4 案3 1段']['files']} ファイル"),
         ("gen", "前処理が作る事実と規則", "評価の前に 1 度", "個体 4,171 と読み戻しの規則 39", "生成（書かれた文にならない）"),
         ("eval", "評価器（現行のまま）", "個体は通常の文", "type_checker そのまま", "書き換え 0 行"),
         ("out", "導く文・違反", "基の関係の文だけ", "一致、違反 0", f"評価 {s0['V4']['ratio']} 倍")])
    FIG["F19"] = flow(Panel, figure, OY, H(5), "案 3（2 段）の構成。宣言なし。1 段目の導く文も個体にして、2 段目で読み戻す。",
        [("eval", "1 段目の評価（橋渡しなし）", "導かれる文を得る", "type_checker そのまま", f"{n(s0['V0']['individuals'] or 66840)} 文を導く"),
         ("gen", "前処理が作る事実と規則", "全関係の文を個体にする", "個体 66,346 と読み戻しの規則 108", "生成（書かれた文にならない）"),
         ("eval", "2 段目の評価", "個体から文を読み戻す", "type_checker そのまま", f"評価の合計 {s0['V5']['ratio']} 倍"),
         ("out", "導く文・違反", "1 段目と同じ集合", "一致、違反 0", "手で書く行 0")])


def add2(FIG, Panel, figure, OY, J, A1, ID):
    """評価軸の図（F14）と、変更の及ぶ範囲の行列（F20）。ID: infra_delta.json。"""
    rows = {(r["scenario"], r["variant"][:2]): r for r in J["rows"] if "variant" in r}
    s0 = {v: rows[("S0", v)]["check"] for v in ("V1", "V2", "V3", "V4", "V5")}
    c = A1["counts"]
    # ---- F14 評価軸
    u, e = Panel(0, OY), Panel(500, OY)
    ax = [("軸 1 確からしさ", "c1", "性質 P1〜P5 を、(a) Lean で証明 (b) 測定 (c) 仮定 に分けた件数",
           f"案1共有 (a){c['V1'].get('a',0)} (b){c['V1'].get('b',0)} (c){c['V1'].get('c',0)}", f"案 3 2 段: (a) {c['V5'].get('a',0)} (b) {c['V5'].get('b',0)} (c) {c['V5'].get('c',0)}"),
          ("軸 2 保守", "c3", "変更シナリオごとの、書かれた文の行の増減と、触るファイルの数", "S4b: 案1層ごと +3 −3", f"案 3 2 段: +0 −0"),
          ("軸 3 実行", "c2", "評価の時間の比、個体の数、評価器の書き換え行", f"案1共有 {s0['V1']['ratio']} 倍・{s0['V1']['individuals']:,} 個体", f"評価器の書き換え {J['checker_patch_lines'] - 1} 行")]
    for p, isu in ((u, True), (e, False)):
        for i, (nm, col, q, ex1, ex2) in enumerate(ax):
            y = 40 + i * 78
            p.node(f"a{i}", 70, y, nm, w=120, cls=f"n {col}", mono=False)
            if isu:
                p.node(f"q{i}", 335, y, "測る量", w=100, cls="n", mono=False); p.edge(f"a{i}", f"q{i}", "", "ink")
                p.text(130, y + 34, q, "t small")
            else:
                p.node(f"q{i}", 335, y, ex1, w=210, cls="n", mono=False); p.edge(f"a{i}", f"q{i}", "", "ink")
                p.text(130, y + 34, ex2, "t small")
    FIG["F14"] = figure(300, "評価軸の全称と一例。3 つの軸（確からしさ、保守、実行可能性）が、それぞれ測る量を持つ。右は現行ライブラリでの値の一例。", [u, e])
    # ---- F20 変更の及ぶ範囲の行列
    VS = ["V1", "V2", "V3", "V4", "V5"]; name = {"V1": "案1共", "V2": "案1層", "V3": "案2", "V4": "案3-1", "V5": "案3-2"}
    u, e = Panel(0, OY), Panel(500, OY)
    gen_ref = {v: s0[v]["individuals"] for v in VS}
    def cell(p, x, y, txt, kind):
        cls = {"hand": "n c1", "gen": "n c2 gen", "none": "n", "x": "n warnn"}[kind]
        p.raw(f'<rect class="{cls}" x="{p.ox+x}" y="{p.oy+y}" width="62" height="30" rx="6"/>')
        p.raw(f'<text class="t small {"b" if kind in ("hand","x") else "mute"}" x="{p.ox+x+31}" y="{p.oy+y+20}" text-anchor="middle">{txt}</text>')
    gen_u = [("S1 関係追加", ["・", "・", "・", "・", "↻"]), ("S2 範囲へ", ["宣言", "宣言", "×", "×", "↻"]),
             ("S3 領域追加", ["↻", "↻", "個体", "↻", "↻"]), ("S4 層が上がる", ["宣言−", "宣言↔", "・", "・", "・"]),
             ("S5 位置追加", ["宣言規則", "宣言規則", "個体規則", "宣言", "↻"])]
    for p, isu in ((u, True), (e, False)):
        for j, v in enumerate(VS): p.raw(f'<text class="t small b" x="{p.ox+100+j*66+31}" y="{p.oy+14}" text-anchor="middle">{name[v]}</text>')
    for i, (lab, cs) in enumerate(gen_u):
        y = 22 + i * 40
        u.text(0, y + 20, lab, "t small")
        for j, t in enumerate(cs):
            kind = "hand" if t in ("宣言", "宣言−", "宣言↔", "個体", "宣言規則", "個体規則") else "gen" if t == "↻" else "x" if t == "×" else "none"
            cell(u, 100 + j * 66, y, t, kind)
    ex_rows = [("S1", "S1 r_new"), ("S2", "S2 範囲へ"), ("S3", "S3 demo"), ("S4a", "S4a 1↑"), ("S4b", "S4b 3↑"), ("S5", "S5 mid")]
    for i, (sc, lab) in enumerate(ex_rows):
        y = 22 + i * 40
        e.text(0, y + 20, lab, "t small")
        for j, v in enumerate(VS):
            r = rows[(sc, v)]; k = r["added"] + r["removed"]
            extra = ID["V1_delta"] if (sc == "S5" and v in ("V1", "V2")) else 0
            d = r["check"]["individuals"] - gen_ref[v]
            if sc == "S2" and v in ("V1", "V3", "V4"): cell(e, 100 + j * 66, y, "×", "x")
            elif k + extra > 0: cell(e, 100 + j * 66, y, f"+{r['added'] + extra} −{r['removed']}", "hand")
            elif d != 0: cell(e, 100 + j * 66, y, f"個体{d:+d}", "gen")
            else: cell(e, 100 + j * 66, y, "・", "none")
    u.text(0, 245, "実線 = 書かれた文の行が変わる", "t small"); u.text(0, 265, "破線 ↻ = 導かれる個体が変わる、× = 置ける範囲の外", "t small")
    e.text(0, 285, "数は書かれた文の行（+追加 −削除）", "t small"); e.text(0, 305, "S5 の案 1 は共通の規則 +14 行を含む", "t small")
    FIG["F20"] = figure(335, "変更の及ぶ範囲の行列。変更シナリオ S1〜S5 を、5 つの案に当てたとき、書かれた文の行が変わる箇所を実線、導かれる個体だけが変わる箇所を破線で示す。右は現行ライブラリでの行数。", [u, e])
