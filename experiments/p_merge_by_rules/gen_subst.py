"""実験P 手順2: 基礎の関係 R ごとに、置換した見方 eq_R を導く規則を作る。
規則の形は、型検査器が法則（law_rule）から読む形（assume・derive・require の原子の並び）と同じ。変数は var1〜var4（ライブラリの変数）。
eq_R(x,y) は、R(x',y') について、same*(x,x') かつ same*(y,y')（same* は、sc_cc_4 に反射を足したもの）。"""
CC = "sc_cc_4"
x, y, u, v = "var1", "var2", "var3", "var4"
a = lambda rel, p, q: {"is": rel, "from": p, "to": q}


def subst_rules(rels):
    rules = []
    for R in rels:
        E = "eq_" + R
        rules += [
            (f"p_{R}_id", {"assume": [a(R, x, y)], "derive": [a(E, x, y)], "require": []}),
            (f"p_{R}_first", {"assume": [a(R, u, y), a(CC, x, u)], "derive": [a(E, x, y)], "require": []}),
            (f"p_{R}_second", {"assume": [a(R, x, v), a(CC, y, v)], "derive": [a(E, x, y)], "require": []}),
            (f"p_{R}_both", {"assume": [a(R, u, v), a(CC, x, u), a(CC, y, v)], "derive": [a(E, x, y)], "require": []}),
        ]
    return rules


def subst_laws(rels):
    """置換可能性: 同じ類の x, y について、eq_R の x の行（x が第1引数）と y の行、x の列と y の列が揃う、という求める法則。"""
    laws = []
    for R in rels:
        E = "eq_" + R
        laws.append((f"pl_{R}_row", {"assume": [a(CC, x, y), a(E, x, u)], "derive": [], "require": [a(E, y, u)]}))
        laws.append((f"pl_{R}_col", {"assume": [a(CC, x, y), a(E, u, x)], "derive": [], "require": [a(E, u, y)]}))
    return laws
