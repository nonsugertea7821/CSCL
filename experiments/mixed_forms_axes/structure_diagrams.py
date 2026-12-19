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
        [("hand", "宣言 bridged(r)", "関係ごとに 1 行（写し先の層が同じ関係だけ）", "bridged2(r_ancestor) など", f"{init['V1 案1 共有']['lines']} 行・{init['V1 案1 共有']['files']} ファイル"),
         ("hand", "橋渡しの規則", "1 度だけ。双方向と主張の規則", "br_rf2・br_fr2・br_rf1・br_fr1・claim", f"{infra['V1']} 行"),
         ("eval", "評価器（頭に関数の項）", "評価器の書き換えが要る", "type_checker の 3 点", f"{J['checker_patch_lines'] - 1} 行"),
         ("gen", "事実の個体 sk(r, x, y)", "評価の中で導かれる", "sk(r_ancestor, j_be, v_transfer)", f"{n(s0['V1']['individuals'])} 個体"),
         ("out", "導く文・違反", "基準と同じ集合", "導く文は一致、違反 0", f"評価 {s0['V1']['ratio']} 倍")])
    FIG["F16"] = flow(Panel, figure, OY, H(5), "案 1（層ごと）の構成。宣言は層を添えて書き、橋渡しの規則は層ごとの組になる。",
        [("hand", "宣言 bridged(r)ₗ", "関係と、その関係の層（L）を書く", "bridged2_1(r_ancestor) など", f"{init['V2 案1 層ごと']['lines']} 行・{init['V2 案1 層ごと']['files']} ファイル"),
         ("hand", "層ごとの橋渡しの規則", "層の数だけ複製", "層 0〜3 の 4 組", f"{infra['V2']} 行"),
         ("eval", "評価器（頭に関数の項）", "案 1 と同じ書き換え", "type_checker の 3 点", f"{J['checker_patch_lines'] - 1} 行"),
         ("gen", "事実の個体（層ごとの関係）", "bf_L の関係に導かれる", "bf0_verb 〜 bf3_verb", f"{n(s0['V2']['individuals'])} 個体"),
         ("out", "導く文・違反", "基準と同じ集合", "導く文は一致、違反 0", f"評価 {s0['V2']['ratio']} 倍")])
    FIG["F17"] = flow(Panel, figure, OY, H(4), "案 2 の構成。事実の個体が文として書かれ、読み戻しの規則が関係ごとに書かれる。評価器は変えない。",
        [("hand", "事実の個体の文", "書かれた文 1 つにつき 3 行", "bf0_verb・bf0_from・bf0_to", f"{n(init['V3 案2']['lines'])} 行（読み戻しの規則を含む）"),
         ("hand", "読み戻しの規則", "基の関係ごとに 1 本", "fr_extends など 39 本", "1 本 5 行"),
         ("eval", "評価器（変えない）", "個体は通常の文", "type_checker そのまま", "書き換え 0 行"),
         ("out", "導く文・違反", "導かれた文は個体にできない", "基の関係 39 の文だけ", f"一致、違反 0、評価 {s0['V3']['ratio']} 倍")])
    FIG["F18"] = flow(Panel, figure, OY, H(5), "案 3（1 段）の構成。書かれるのは宣言だけで、前処理が事実の個体と読み戻しの規則を作る。",
        [("hand", "宣言 bridged(r)", "基の関係ごとに 1 行", "bridged2(extends) など", f"{init['V4 案3 1段']['lines']} 行・{init['V4 案3 1段']['files']} ファイル"),
         ("gen", "前処理が作る事実と規則", "評価の前に 1 度", "個体 4,171 と読み戻しの規則 39", "生成（書かれた文にならない）"),
         ("eval", "評価器（変えない）", "個体は通常の文", "type_checker そのまま", "書き換え 0 行"),
         ("out", "導く文・違反", "基の関係の文だけ", "一致、違反 0", f"評価 {s0['V4']['ratio']} 倍")])
    FIG["F19"] = flow(Panel, figure, OY, H(5), "案 3（2 段）の構成。宣言なし。1 段目の導く文も個体にして、2 段目で読み戻す。",
        [("eval", "1 段目の評価（橋渡しなし）", "導かれる文を得る", "type_checker そのまま", f"{n(s0['V0']['individuals'] or 66840)} 文を導く"),
         ("gen", "前処理が作る事実と規則", "全関係の文を個体にする", "個体 66,346 と読み戻しの規則 108", "生成（書かれた文にならない）"),
         ("eval", "2 段目の評価", "個体から文を読み戻す", "type_checker そのまま", f"評価の合計 {s0['V5']['ratio']} 倍"),
         ("out", "導く文・違反", "1 段目と同じ集合", "一致、違反 0", "手で書く行 0")])
