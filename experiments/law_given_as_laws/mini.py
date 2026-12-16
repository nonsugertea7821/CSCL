"""この実験の中だけの評価（#216・#243 と同じ方式）。型検査器の evaluate と違い、導く側に項（タプル）を持てる。
文は (関係, 引数...) のタプル。変数は '?' で始まる文字列。前提の ('not', 原子) は、書かれていない（導かれていない）こと。
規則は (名前, [前提...], [導く文...])。群（group）ごとに、不動点まで素朴に閉じる。否定は、前の群の結果だけを見る。"""


def walk(pat, fact, b):
    if len(pat) != len(fact):
        return None
    b = dict(b)
    for p, x in zip(pat, fact):
        if isinstance(p, str) and p.startswith("?"):
            if b.setdefault(p, x) != x:
                return None
        elif isinstance(p, tuple):
            r = walk(p, x, b) if isinstance(x, tuple) else None
            if r is None:
                return None
            b = r
        elif p != x:
            return None
    return b


def subst(t, b):
    if isinstance(t, str) and t.startswith("?"):
        return b[t]
    if isinstance(t, tuple):
        return tuple(subst(x, b) for x in t)
    return t


class World:
    def __init__(self, facts=()):
        self.rel = {}
        self.n = 0
        for f in facts:
            self.add(f)

    def add(self, f):
        s = self.rel.setdefault(f[0], set())
        if f in s:
            return False
        s.add(f)
        self.n += 1
        return True

    def has(self, f):
        return f in self.rel.get(f[0], ())

    def find(self, pat, b):
        for f in list(self.rel.get(pat[0], ())):
            r = walk(pat, f, b)
            if r is not None:
                yield r


def matches(prem, w, b=None, i=0):
    b = b or {}
    if i == len(prem):
        yield b
        return
    p = prem[i]
    if p[0] == "not":
        if not any(True for _ in w.find(p[1], b)):
            yield from matches(prem, w, b, i + 1)
        return
    for nb in w.find(p, b):
        yield from matches(prem, w, nb, i + 1)


def close(rules, w):
    """規則の集まり（1 つの群）を、不動点まで当てる。導いた文の数を返す。"""
    added = 0
    while True:
        new = []
        for _, prem, heads in rules:
            for b in matches(prem, w):
                new += [subst(h, b) for h in heads]
        n = sum(1 for f in new if w.add(f))
        added += n
        if not n:
            return added
