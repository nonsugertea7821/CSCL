import html, math
E = html.escape
W = 940
# 役割の色: スロットごとに 1 色。全称側と一例側で同じ役割は同じ色。
DEFS = """<defs>
""" + "".join(f'<marker id="a-{c}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0 L10,5 L0,10 z" class="m-{c}"/></marker>' for c in ("ink","c1","c2","c3","c4","warn","mute")) + "</defs>"

class Panel:
    def __init__(self, ox, oy=0):
        self.ox, self.oy, self.out, self.nodes = ox, oy, [], {}
    def node(self, key, x, y, text, w=None, cls="n", mono=True):
        w = w or max(36, 8.2*len(text) + 18) if mono else (w or 36)
        h = 30
        self.nodes[key] = (self.ox+x, self.oy+y, w/2, h/2)
        c = "t mono" if mono else "t"
        self.out.append(f'<rect class="{cls}" x="{self.ox+x-w/2}" y="{self.oy+y-h/2}" width="{w}" height="{h}" rx="7"/>')
        self.out.append(f'<text class="{c}" x="{self.ox+x}" y="{self.oy+y+4.5}" text-anchor="middle">{E(text)}</text>')
    def _edge_pt(self, key, tx, ty):
        cx, cy, hw, hh = self.nodes[key]; dx, dy = tx-cx, ty-cy
        if dx == 0 and dy == 0: return cx, cy
        t = min(hw/abs(dx) if dx else 1e9, hh/abs(dy) if dy else 1e9)
        return cx+dx*t, cy+dy*t
    def edge(self, a, b, label, col, derived=False, bend=0, lx=0, ly=0, lcls=None, neg=False, both=False):
        ax, ay, _, _ = self.nodes[a]; bx, by, _, _ = self.nodes[b]
        mx, my = (ax+bx)/2, (ay+by)/2
        nx, ny = -(by-ay), (bx-ax); L = math.hypot(nx, ny) or 1
        cx, cy = mx + nx/L*bend, my + ny/L*bend
        tgt_a = (cx, cy) if bend else (bx, by); tgt_b = (cx, cy) if bend else (ax, ay)
        p0 = self._edge_pt(a, *tgt_a); p1 = self._edge_pt(b, *tgt_b)
        cls = f"e e-{col}" + (" der" if derived else "") + (" neg" if neg else "")
        mk = f' marker-end="url(#a-{col})"' + (f' marker-start="url(#a-{col})"' if both else "")
        if bend: d = f"M{p0[0]:.1f},{p0[1]:.1f} Q{cx:.1f},{cy:.1f} {p1[0]:.1f},{p1[1]:.1f}"
        else: d = f"M{p0[0]:.1f},{p0[1]:.1f} L{p1[0]:.1f},{p1[1]:.1f}"
        self.out.append(f'<path class="{cls}" d="{d}"{mk}/>')
        if label:
            qx = .25*p0[0] + .5*cx + .25*p1[0] if bend else (p0[0]+p1[0])/2
            qy = .25*p0[1] + .5*cy + .25*p1[1] if bend else (p0[1]+p1[1])/2
            self.out.append(f'<text class="{lcls or "t mono lab"} l-{col}" x="{qx+lx:.1f}" y="{qy+ly:.1f}" text-anchor="middle">{E(label)}</text>')
    def text(self, x, y, s, cls="t", anchor="start"):
        self.out.append(f'<text class="{cls}" x="{self.ox+x}" y="{self.oy+y}" text-anchor="{anchor}">{E(s)}</text>')
    def chip(self, x, y, s, col, w=None):
        w = w or 8.0*len(s) + 20
        self.out.append(f'<rect class="chip chip-{col}" x="{self.ox+x}" y="{self.oy+y}" width="{w}" height="24" rx="12"/>')
        self.out.append(f'<text class="t mono small chipt-{col}" x="{self.ox+x+w/2}" y="{self.oy+y+16}" text-anchor="middle">{E(s)}</text>')
        return w
    def raw(self, s): self.out.append(s)

def figure(h, label, panels, mid_label="代入"):
    body = [f'<svg viewBox="0 0 {W} {h}" role="img" aria-label="{E(label)}">', DEFS]
    body.append(f'<text class="t b mute" x="0" y="16">全称（形）</text><text class="t b mute" x="500" y="16">一例（実ライブラリ）</text>')
    body.append(f'<line class="sep" x1="{W/2}" y1="8" x2="{W/2}" y2="{h-4}"/>')
    for p in panels: body += p.out
    body.append("</svg>")
    return "\n".join(body)

def chips(p, y, pairs):
    x = 0
    for name, val, col in pairs:
        s = f"{name} = {val}"
        w = p.chip(x, y, s, col)
        x += w + 8

FIG = {}
OY = 30  # 見出しの下

# ---- 1. 包含 ----
u, e = Panel(0, OY), Panel(500, OY)
for p, (x, y), nm, rr, ss in ((u, ("x", "y"), "宣言 incl(R, S)", "R", "S"), (e, ("j_be", "v_transfer"), "宣言 incl(extends, r_parent)", "extends", "r_parent")):
    p.chip(0, 0, nm, "ink", w=(210 if p is u else 300))
    p.node("x", 70, 85, x, w=(40 if p is u else None)); p.node("y", 370, 85, y, w=(40 if p is u else None))
    p.edge("x", "y", rr, "c1", lcls="t mono lab", ly=-8)
    p.edge("x", "y", ss, "c2", derived=True, bend=70, ly=18)
    p.text(0, 175, "R(x, y)  ならば  S(x, y)" if p is u else "extends(j_be, v_transfer)  ならば  r_parent(j_be, v_transfer)", "t mono small")
FIG["F1"] = figure(215, "包含の全称法則と一例。R(x,y) ならば S(x,y)。例は extends(j_be, v_transfer) ならば r_parent(j_be, v_transfer)。", [u, e])

# ---- 2. 合成 ----
u, e = Panel(0, OY), Panel(500, OY)
for p, names, rel in ((u, ("x", "z", "y"), ("R", "S", "T")), (e, ("j_be", "v_transfer", "occurrent"), ("r_parent", "r_ancestor", "r_ancestor"))):
    wl = 40 if p is u else None
    p.chip(0, 0, "宣言 comp(R, S, T)" if p is u else "宣言 comp(r_parent, r_ancestor, r_ancestor)", "ink", w=(190 if p is u else 340))
    p.node("x", 50, 90, names[0], w=(40 if p is u else None))
    p.node("z", 215, 90, names[1], w=(40 if p is u else None))
    p.node("y", 385, 90, names[2], w=(40 if p is u else None))
    p.edge("x", "z", rel[0], "c1", ly=-22); p.edge("z", "y", rel[1], "c2", ly=-22)
    p.edge("x", "y", rel[2], "c3", derived=True, bend=80, ly=18)
    p.text(0, 190, "R(x, z) と S(z, y) がつながれば  T(x, y)" if p is u else "r_parent と r_ancestor がつながれば  r_ancestor(j_be, occurrent)", "t mono small")
FIG["F2"] = figure(225, "合成の全称法則と一例。R(x,z) と S(z,y) がつながれば T(x,y)。例は j_be から v_transfer、occurrent へ。", [u, e])

# ---- 3. 位置の名前 ----
u, e = Panel(0, OY), Panel(500, OY)
data = [(u, dict(x="x", k="k", e="e", P="P", R="R", chip="宣言 end(P, R)", s1="x の限定 m は、k を位置 P で指す", s2="k の P 側の端が e で、e が置かれるなら  x も置かれる")),
        (e, dict(x="inference", k="v_perform", e="occurrent", P="to", R="r_end_to", chip="宣言 end(to, r_end_to)", s1="inference の限定 m は、v_perform を位置 to で指す", s2="v_perform の to 側の端が occurrent で、置かれるなら inference も置かれる"))]
for p, d in data:
    isu = p is u
    p.chip(0, 0, d["chip"], "ink", w=(190 if isu else 260))
    p.node("x", 50, 90, d["x"], w=(40 if isu else None)); p.node("k", 225, 90, d["k"], w=(40 if isu else None)); p.node("e", 390, 90, d["e"], w=(40 if isu else None))
    p.edge("x", "k", "限定 m · 位置 " + d["P"], "c4", ly=-22, lcls="t small lab")
    p.edge("k", "e", d["R"], "c1", ly=-22)
    p.raw(f'<text class="t small l-ink" x="{p.ox+390}" y="{p.oy+130}" text-anchor="middle">置かれる</text>')
    p.raw(f'<text class="t small l-c3" x="{p.ox+4}" y="{p.oy+130}" text-anchor="start">置かれる（導かれる）</text>')
    p.text(0, 175, d["s1"], "t small"); p.text(0, 195, d["s2"], "t small")
FIG["F3"] = figure(255, "位置の名前 P と、位置ごとの関係 R を宣言で対にした全称法則と一例。例は inference の限定が v_perform を位置 to で指し、to 側の端 occurrent が置かれるなら inference も置かれる。", [u, e])

# ---- 4. 文を個体にする（F） ----
u, e = Panel(0, OY), Panel(500, OY)
for p, nm in ((u, ("x", "y", "r", "f", "")), (e, ("ja_basic", "syntax", "v_use", "ifact …ja_basic.yaml 0", ""))):
    isu = p is u
    p.node("x", 70, 40, nm[0], w=(40 if isu else 100)); p.node("y", 370, 40, nm[1], w=(40 if isu else 100))
    p.edge("x", "y", nm[2], "c1", ly=-8)
    p.node("f", 220, 130, nm[3], w=(60 if isu else 210), cls="n f")
    p.node("v", 220, 200, nm[2], w=(40 if isu else 100), cls="n c1")
    p.edge("f", "x", "fact_from", "ink", lcls="t mono small lab", lx=-48, ly=0)
    p.edge("f", "y", "fact_to", "ink", lcls="t mono small lab", lx=44, ly=0)
    p.edge("f", "v", "fact_verb", "ink", lcls="t mono small lab", lx=40, ly=0)
    if isu: p.text(0, 245, "文 r(x, y) を、1 つの個体 f と 3 本の文で書く", "t small")
    else: p.text(0, 245, "v_use(ja_basic, syntax) が、ライブラリでは個体として書かれている", "t small")
FIG["F4"] = figure(290, "文を個体にする全称の形と一例。文 r(x,y) を個体 f と、fact_verb・fact_from・fact_to の 3 本で書く。例は v_use(ja_basic, syntax)。", [u, e])

# ---- 5. 法則を個体にする（L） ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    p.node("l", 220, 25, "ℓ" if isu else "ancestor_by_step", w=(40 if isu else None), cls="n f")
    pr = ["R(x, z)", "S(z, y)"] if isu else ["r_parent(var1, var3)", "r_ancestor(var3, var2)"]
    co = "T(x, y)" if isu else "r_ancestor(var1, var2)"
    p.node("p1", 105, 105, pr[0], w=(70 if isu else None), cls="n c1"); p.node("p2", 340, 105, pr[1], w=(70 if isu else None), cls="n c2")
    p.node("c", 220, 185, co, w=(70 if isu else None), cls="n c3")
    p.edge("l", "p1", "v_assume", "ink", lcls="t mono small lab", lx=-38, ly=0); p.edge("l", "p2", "v_assume", "ink", lcls="t mono small lab", lx=38, ly=0)
    p.edge("l", "c", "v_derive", "ink", lcls="t mono small lab", lx=34, ly=48)
    p.text(0, 235, "法則 ℓ が、前提の文と結論の文を持つ個体" if isu else "ancestor_by_step が、前提 2 文と結論 1 文を持つ個体", "t small")
FIG["F5"] = figure(285, "法則を個体にする全称の形と一例。法則 ℓ が前提の文と結論の文を持つ。例は ancestor_by_step。", [u, e])

# ---- 6. 橋渡し ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    p.raw(f'<text class="t small mute" x="{p.ox}" y="{p.oy+4}">{{R, P}} の世界</text><text class="t small mute" x="{p.ox}" y="{p.oy+114}">F・L の世界</text>')
    p.node("x", 50, 60, "x" if isu else "j_be", w=(40 if isu else None)); p.node("y", 250, 60, "y" if isu else "occurrent", w=(40 if isu else None))
    p.edge("x", "y", "r" if isu else "r_ancestor", "c1", ly=-8)
    p.edge("x", "y", "q" if isu else "r_parent", "mute", bend=-55, ly=-2, lcls="t mono lab l-mute")
    p.node("s", 220, 160, "sk(r, x, y)" if isu else "sk(r_ancestor, j_be, occurrent)", w=(100 if isu else None), cls="n f")
    p.out.append(f'<path class="e e-c2" d="M{p.ox+150},{p.oy+78} L{p.ox+150},{p.oy+143}" marker-end="url(#a-c2)" marker-start="url(#a-c2)"/>')
    p.raw(f'<text class="t mono small l-c2" x="{p.ox+160}" y="{p.oy+114}">{"bridged(r)" if isu else "bridged(r_ancestor)"}</text>')
    p.text(0, 215, "宣言のある r だけが個体に写り、q は写らない" if isu else "r_ancestor は個体に写り、r_parent は写らない", "t small")
FIG["F6"] = figure(255, "橋渡しの全称の形と一例。bridged(r) の宣言のある関係 r の文だけが事実の個体 sk に写る。例は r_ancestor が写り、r_parent は写らない。", [u, e])

# ---- 7. 層と共有 ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    a, b = ("r₀", "r₁") if isu else ("extends", "r_root")
    wa, wb = (60, 60) if isu else (100, 100)
    p.raw(f'<text class="t small b" x="{p.ox}" y="{p.oy+6}">写し先を 1 組で共有</text>')
    p.node("a", 60, 55, a, w=wa); p.node("b", 380, 55, b, w=wb)
    p.edge("a", "b", "¬", "warn", neg=True, ly=-8, lcls="t b l-warn")
    p.node("bf", 220, 125, "bf", w=60, cls="n f")
    p.edge("a", "bf", "", "ink", both=True); p.edge("b", "bf", "", "ink", both=True)
    p.text(0, 175, "r₁ → bf → r₀ → ¬ → r₁  の循環" if isu else "r_root → bf → extends → ¬ → r_root  の循環", "t small l-warn")
    p.raw(f'<text class="t small b" x="{p.ox}" y="{p.oy+206}">写し先を層ごとに分ける</text>')
    p.node("a2", 60, 250, a, w=wa); p.node("b2", 380, 250, b, w=wb)
    p.edge("a2", "b2", "¬", "warn", neg=True, ly=-8, lcls="t b l-warn")
    p.node("f0", 60, 322, "bf₀", w=60, cls="n f"); p.node("f1", 380, 322, "bf₁", w=60, cls="n f")
    p.edge("a2", "f0", "", "ink", both=True); p.edge("b2", "f1", "", "ink", both=True)
    p.text(130, 328, "r₁ から r₀ への道は切れている" if isu else "r_root から extends への道は切れている", "t small l-ok")
FIG["F7"] = figure(395, "層をまたぐ橋渡しの全称の形と一例。r₀ から r₁ に否定の辺があるとき、写し先 bf を共有すると r₁ から bf、r₀ を通って戻る循環ができる。層ごとに bf₀・bf₁ に分けると戻る道が切れる。例は extends と r_root。", [u, e])


# ---- 8. 案の違い（個体をいつ作るか） ----
u, e = Panel(0, OY), Panel(500, OY)
rows = [("案 1  評価の中で作る", "c1", False, "頭の項", ("r(x, y)", "sk(r, x, y)"), ("extends(j_be, v_transfer)", "sk(extends, j_be, v_transfer)")),
        ("案 2  宣言の文で書く", "c2", False, "書かれる", ("r(x, y)", "f"), ("v_use(ja_basic, syntax)", "ifact …ja_basic.yaml 0")),
        ("案 3  前処理で作る", "c3", True, "前処理", ("r(x, y)", "f"), ("extends(j_be, v_transfer)", "f（extends, j_be, v_transfer）"))]
for p in (u, e):
    isu = p is u
    for i, (nm, col, der, lab, ul, el) in enumerate(rows):
        y0 = i*138
        p.chip(0, y0, nm, col, w=190)
        a, b = (ul if isu else el)
        wa = 80 if isu else max(120, 8.2*len(a)+18); wb = 100 if isu else max(120, 8.2*len(b)+18)
        p.node(f"a{i}", 150, y0+50, a, w=wa); p.node(f"b{i}", 150, y0+112, b, w=wb, cls=f"n {col}")
        p.edge(f"a{i}", f"b{i}", lab, col, derived=der, lcls="t small lab", lx=(wa if False else 40), ly=4)
    p.text(0, 452, "個体の作り手が違い、できる個体の形は同じ（動詞・始点・終点）", "t small")
FIG["F8"] = figure(495, "事実の個体をいつ作るかの 3 案。案 1 は評価の中で頭の項として、案 2 は宣言の文で、案 3 は前処理が作る。", [u, e])

# ---- 9. 一意辞書 ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    p.chip(0, 0, "一意辞書: entry(語, 概念) が 1 対 1" if isu else "一意辞書（実データの一部）", "ink", w=(260 if isu else 230))
    p.raw(f'<text class="t small mute" x="{p.ox+70}" y="{p.oy+56}" text-anchor="middle">概念</text><text class="t small mute" x="{p.ox+370}" y="{p.oy+56}" text-anchor="middle">語</text>')
    cs = ["c₁", "c₂", "c₃"] if isu else ["j_come", "j_go", "j_put"]
    ws = ["w₁", "w₂", "w₃"] if isu else ["到来", "動く", "置く"]
    for i, (c, w) in enumerate(zip(cs, ws)):
        y = 90 + i*55
        p.node(f"c{i}", 70, y, c, w=(44 if isu else 90), cls="n c1"); p.node(f"w{i}", 370, y, w, w=(44 if isu else 90), cls="n c2", mono=isu)
        p.edge(f"c{i}", f"w{i}", "entry" if i == 0 else "", "ink", lcls="t mono small lab", ly=-8)
    p.text(0, 262, "各概念に語が 1 つ、各語に概念が 1 つ" if isu else "ja_basic の語彙は、語と概念が 1 対 1 に並ぶ", "t small")
FIG["F9"] = figure(315, "一意辞書の全称の形と一例。語と概念が 1 対 1。例は ja_basic の j_come、j_go、j_put とその表示語。", [u, e])

# ---- 10. 多義・同義を許可した辞書 ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    p.chip(0, 0, "多義・同義を許可した辞書" if isu else "実データ（多義）と、私が置いた同義の例", "ink", w=(240 if isu else 340))
    p.raw(f'<text class="t small mute" x="{p.ox+70}" y="{p.oy+56}" text-anchor="middle">概念</text><text class="t small mute" x="{p.ox+370}" y="{p.oy+56}" text-anchor="middle">語</text>')
    cA, cB, wA, cC, wB, wC = (("c₁", "c₂", "w₁", "c₃", "w₂", "w₃") if isu else ("r_verb", "r_isverb", "動詞である", "j_go", "動く", "move"))
    mk = 44 if isu else 100
    p.node("c1", 70, 90, cA, w=mk, cls="n c1"); p.node("c2", 70, 140, cB, w=mk, cls="n c1")
    p.node("w1", 370, 115, wA, w=(44 if isu else 110), cls="n c2", mono=isu)
    p.edge("c1", "w1", "", "ink"); p.edge("c2", "w1", "", "ink")
    p.node("c3", 70, 215, cC, w=mk, cls="n c1")
    p.node("w2", 370, 195, wB, w=44 if isu else 70, cls="n c2", mono=isu); p.node("w3", 370, 235, wC, w=44 if isu else 70, cls="n c2", mono=True)
    p.edge("c3", "w2", "", "ink"); p.edge("c3", "w3", "", "ink", derived=not isu)
    p.raw(f'<text class="t small b" x="{p.ox+215}" y="{p.oy+82}" text-anchor="middle">多義</text>')
    p.raw(f'<text class="t small b" x="{p.ox+215}" y="{p.oy+190}" text-anchor="middle">同義</text>')
    p.text(0, 285, "1 つの語が複数の概念、1 つの概念が複数の語" if isu else "同義の行（破線）は、第二の言語を足したときの形。実データの同義は 0 組", "t small")
FIG["F10"] = figure(325, "多義・同義を許可した辞書の全称の形と一例。多義は 1 つの語が 2 つの概念を指す。同義は 1 つの概念が 2 つの語を持つ。例は動詞である（r_verb と r_isverb）。同義の行は私が置いた例。", [u, e])

# ---- 11. 辞書の項目を個体・文で書く（D2） ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    p.chip(0, 0, "辞書の項目 = 語の個体 1 つと文 1 つ" if isu else "ja_dict 領域（実験で作った）", "ink", w=(260 if isu else 230))
    p.node("w", 120, 95, "w" if isu else "w0", w=(40 if isu else 60), cls="n c2")
    p.node("c", 370, 95, "c" if isu else "ja_basic.j_go", w=(40 if isu else 130), cls="n c1")
    p.edge("w", "c", "v_refer", "c2", lcls="t mono small lab", ly=-10)
    p.raw(f'<text class="t mono small l-c2" x="{p.ox+120}" y="{p.oy+142}" text-anchor="middle">{"w = {is: word, val: {text: 語}}" if isu else "{is: word, val: {text: 動く}}"}</text>')
    p.text(0, 205, "語は個体の text 値で、概念は既存のノード" if isu else "辞書の中身は、検査器が読む CSCL の個体と文", "t small")
FIG["F11"] = figure(250, "辞書の項目を CSCL の個体と文で書く全称の形と一例。語の個体 w が text の値を持ち、v_refer で概念 c を指す。例は w0（text は動く）が ja_basic.j_go を指す。", [u, e])

# ---- 12. 辞書の誤りを法則で検出する ----
u, e = Panel(0, OY), Panel(500, OY)
for p in (u, e):
    isu = p is u
    p.chip(0, 0, "法則: 語が指す相手は、領域にある" if isu else "ja_dict の法則 dict_target_concept", "ink", w=(250 if isu else 270))
    p.node("w", 70, 85, "w" if isu else "w0", w=(40 if isu else 60), cls="n c2")
    p.node("c", 240, 85, "c" if isu else "ja_basic.j_go", w=(40 if isu else 130), cls="n c1")
    p.edge("w", "c", "v_refer", "c2", lcls="t mono small lab", ly=-10)
    p.node("k", 390, 85, "r_known(c)" if isu else "r_known", w=(90 if isu else 90), cls="n c3")
    p.edge("c", "k", "求める", "c3", derived=True, lcls="t small lab", ly=-10)
    p.node("w2", 70, 175, "w'" if isu else "w1", w=(40 if isu else 60), cls="n c2")
    p.node("c2", 240, 175, "c'" if isu else "std.no_such_node", w=(40 if isu else 150), cls="n warnn")
    p.edge("w2", "c2", "v_refer", "c2", lcls="t mono small lab", ly=-10)
    p.raw(f'<text class="t small l-warn" x="{p.ox+390}" y="{p.oy+180}" text-anchor="middle">違反 1 件</text>')
    p.text(0, 235, "c' が領域にないとき、法則に反する束縛として報告される" if isu else "存在しない概念を指す項目は、検査の失敗になる", "t small")
FIG["F12"] = figure(280, "辞書の誤りを法則で検出する全称の形と一例。語の個体 w が指す概念 c が領域にあれば r_known(c) が成り立つ。領域にない概念 c' を指す項目は違反になる。例は ja_basic.j_go を指す項目は通り、std.no_such_node を指す項目は違反 1 件。", [u, e])

# ---- 13. 辞書の型 = 置く法則の集まり ----
u, e = Panel(0, OY), Panel(500, OY)
rows = [("一意辞書", True, True), ("多義を許可", False, True), ("同義を許可", True, False), ("両方を許可", False, False)]
for p in (u, e):
    isu = p is u
    off = 0 if isu else -65
    p.text(150+off, 14, "W 語→1概念", "t small b"); p.text(290+off, 14, "C 概念→1語", "t small b")
    for i, (nm, w, c) in enumerate(rows):
        y = 40 + i*46
        p.text(0, y+18, nm, "t small")
        for x, on, col in ((170+off, w, "c2"), (310+off, c, "c1")):
            p.out.append(f'<rect class="n {col if on else ""}" x="{p.ox+x}" y="{p.oy+y}" width="60" height="28" rx="7" {"" if on else "style=\"stroke-dasharray:4 4\""}/>')
            p.out.append(f'<text class="t small {"b" if on else "mute"}" x="{p.ox+x+30}" y="{p.oy+y+19}" text-anchor="middle">{"置く" if on else "置かない"}</text>')
    if isu:
        p.text(0, 245, "辞書の領域に置く法則の集まりで、型が決まる", "t small")
    else:
        p.text(322, 40+46*1+18, "← 現行の辞書は通る", "t small l-c3")
        p.text(322, 40+46*0+18, "W: 2 語が違反", "t small l-warn")
        p.text(322, 40+46*2+18, "C: 同義の例が違反", "t small l-warn")
        p.text(0, 245, "実験の結果（辞書の領域に法則を置いて検査）", "t small")
FIG["F13"] = figure(285, "辞書の型は、辞書の領域に置く法則 W（語は 1 つの概念だけを指す）と C（概念は 1 つの語だけを持つ）の有無で決まる。実データでは、W を置くと動詞である と個体の種類の 2 語が違反し、同義の例を足すと C が違反する。", [u, e])

import sys, json
_D = "/tmp/claude-0/s/058073541650/scratchpad/wt14/experiments/mixed_forms_axes"
sys.path.insert(0, _D); import structure_diagrams as SD
_J = json.load(open(_D + "/results/scenarios.json")); _A = json.load(open(_D + "/results/axis1.json")); _I = json.load(open(_D + "/results/infra_delta.json"))
SD.add(FIG, Panel, figure, OY, _J); SD.add2(FIG, Panel, figure, OY, _J, _A, _I)

PAGE = open("template3.html", encoding="utf-8").read()
for k, v in FIG.items(): PAGE = PAGE.replace("@@" + k + "@@", f'<div class="scroll">{v}</div>')
open("index3.html", "w", encoding="utf-8").write(PAGE)
print(len(PAGE))
