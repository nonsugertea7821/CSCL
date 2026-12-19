"""（#277）案ごとの評価を、現行ライブラリ（#269 のブランチ）の状態（法則と文）に対して実行する共通部。
型検査器は、`exp/mixed-forms` の real_mixed_pre.py と同じ 3 点の書き換え（頭の関数の項、関係の変数の引数への代入、導かれる関係の原子の扱い）に、
位置名 `mid`（第 3 の位置。S5 用）を読む書き換え 2 点を足して、メモリ上で使う（リポジトリのファイルは変えない）。"""
import sys, time, types, collections, re, copy, difflib

def load_checker(ROOT):
    path = ROOT + "/cscl/bootstrap/type_checker/type_checker.py"
    orig = open(path, encoding="utf-8").read(); src = orig
    def sub(old, new):
        nonlocal src
        assert old in src, old[:60]; src = src.replace(old, new)
    sub('heads = lambda cs, b, outs: [(rel, tuple(b.get(a, a) if a in V else a for a in args)) for rel, args in outs]',
        '''def _sub(a, b):
            if isinstance(a, tuple): return tuple(_sub(x, b) for x in a)
            return b.get(a, a) if a in V else a
        heads = lambda cs, b, outs: [(rel, tuple(_sub(a, b) for a in args)) for rel, args in outs]''')
    sub('sub = lambda f: {**f, "is": short(b[f["is"]])} if f.get("is") in relvars else f',
        '''def _ra(a):
                if isinstance(a, tuple): return tuple(_ra(x) for x in a)
                return short(b[a]) if a in relvars else a
            sub = lambda f: {**{k: (_ra(v) if k in ("from", "to", "mid") else v) for k, v in f.items()}, **({"is": short(b[f["is"]])} if f.get("is") in relvars else {})}''')
    sub('and any(a in relvars for a in atom(f)[2])]', 'and any(a in relvars for a in atom(f)[2]) and atom(f)[1] not in heads]')
    n3 = len(src.splitlines())
    # 位置 mid（S5）: atom が mid を読む
    sub('tuple(f[k] for k in ("from", "to") if k in f)', 'tuple(f[k] for k in ("from", "to", "mid") if k in f)')
    patch_lines = sum(1 for l in difflib.unified_diff(orig.splitlines(), src.splitlines(), lineterm="", n=0) if l[:1] in "+-" and l[:3] not in ("+++", "---"))
    sys.path.insert(0, ROOT + "/cscl/bootstrap/type_checker")
    T = types.ModuleType("tc_patched"); T.__file__ = path
    sys.modules["tc_patched"] = T; exec(compile(src, path, "exec"), T.__dict__)
    return T, orig, src

POS = ("from", "to", "mid")
def A(r, *a, neg=False):
    d = {"is": r}
    for k, v in zip(POS, a): d[k] = v
    if neg: d["neg"] = True
    return d

def law_lines(name, l):
    """法則 1 本を、ライブラリの書式（個体 1 行 + 原子 1 行ずつ）で書いたときの行の並び。"""
    out = [f"  {name}: {{is: law_rule}}"]
    for part, w in (("assume", "v_assume"), ("derive", "v_derive"), ("require", "v_require")):
        for a in l[part]:
            out.append(f"  - {{is: {w}, from: {name}, to: {a}}}")
    return out

class World:
    def __init__(self, T, rules, facts, V):
        self.T, self.rules, self.facts, self.V = T, rules, facts, V
        self.W = V | {"var3", "var4", "rel_r"}
    def copy(self): return World(self.T, copy.deepcopy(self.rules), list(self.facts), self.V)
    def arities(self):
        T = self.T; ar = collections.defaultdict(set)
        for _, l in self.rules:
            for k in ("assume", "derive", "require"):
                for f in l[k]:
                    n, r, a = T.atom(f)
                    if r and r not in self.V and r != "same": ar[r].add(len(a))
        for rel, xs in self.facts: ar[rel].add(len(xs))
        return ar
    def expanded(self):
        F = self.T.Facts(list(self.facts)); ex, errs = self.T.expand_relation_vars(self.rules, F, self.W)
        return ex
    def heads(self):
        return {self.T.atom(h)[1] for _, l in self.expanded() for h in l["derive"]}
    def levels(self):
        T = self.T; lv = collections.defaultdict(int); ex = self.expanded()
        for _ in range(400):
            ch = False
            for _, l in ex:
                for h in l["derive"]:
                    hr = T.atom(h)[1]
                    for p in l["assume"]:
                        n, r, _a = T.atom(p)
                        need = lv[r] + (1 if (n or T.counted(p)) else 0)
                        if need > lv[hr]: lv[hr] = need; ch = True
            if not ch: break
        return lv
    def deps(self):
        """関係 → それを導くために読む関係の集合。"""
        T = self.T; d = collections.defaultdict(set)
        for _, l in self.expanded():
            for h in l["derive"]:
                for p in l["assume"]: d[T.atom(h)[1]].add(T.atom(p)[1])
        return d
    def run(self, rules=(), facts=()):
        T = self.T
        F = T.Facts(list(self.facts) + list(facts)); ex, errs = T.expand_relation_vars(list(self.rules) + list(rules), F, self.W)
        t = time.time(); bad = T.evaluate(ex, F, self.W); sec = time.time() - t
        return F, len(ex), len(errs), bad, sec

def bridging_rules(L, ars, tag=""):
    """L: 層の添え字（共有なら 0）。ars: 橋渡しする項の数の集合。事実の個体の関係は bf{L}_verb / _from / _to / _mid / _stated。"""
    v, st = f"bf{L}_verb", f"bf{L}_stated"
    pos = {1: ("from",), 2: ("from", "to"), 3: ("from", "to", "mid")}
    vars_ = ("var1", "var2", "var5")
    out = []
    for a in sorted(ars):
        sk = ("sk", "rel_r") + vars_[:a]
        b = f"bridged{a}_{L}" if L != "" else f"bridged{a}"
        rf = [A(f"bf{L}_{p}", sk, vars_[i]) for i, p in enumerate(pos[a])]
        out.append((f"br_rf{a}_{L}", {"kind": "law_rule", "assume": [A(b, "rel_r"), A("rel_r", *vars_[:a])], "derive": [A(v, sk, "rel_r")] + rf, "require": []}))
        fr = [A(f"bf{L}_{p}", "var3", vars_[i]) for i, p in enumerate(pos[a])]
        out.append((f"br_fr{a}_{L}", {"kind": "law_rule", "assume": [A(v, "var3", "rel_r")] + fr + [A(b, "rel_r")], "derive": [A("rel_r", *vars_[:a])], "require": []}))
    out.append((f"claim_{L}", {"kind": "law_rule", "assume": [A(v, "var3", "var4")], "derive": [A(st, "var3")], "require": []}))
    return out

def readback(r, a, L=0):
    pos = ("from", "to", "mid")
    vars_ = ("var1", "var2", "var5")
    return (f"fr_{r}", {"kind": "law_rule", "assume": [A(f"bf{L}_verb", "var3", r)] + [A(f"bf{L}_{p}", "var3", vars_[i]) for i, p in enumerate(pos[:a])], "derive": [A(r, *vars_[:a])], "require": []})

def individuals(sentences, L=0):
    """文 (関係, 引数の並び) の並び → 事実の個体の文（bf{L}_verb / _from / _to / _mid）。"""
    out = []; pos = ("from", "to", "mid")
    for rel, args in sentences:
        i = "sk(" + ",".join([rel] + [str(x) for x in args]) + ")"
        out.append((f"bf{L}_verb", (i, rel)))
        for p, x in zip(pos, args): out.append((f"bf{L}_{p}", (i, x)))
    return out
