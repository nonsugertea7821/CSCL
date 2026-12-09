"""基準の2カウンタ機械と、3つの案（動詞の集まり）。"""
from sim import Verb, State, UNST

# プログラム: 命令の並び。("inc", c, j) / ("dec", c, jnz, jz) / ("halt",)。カウンタは "a", "b"。
def reference(prog, a, b, limit=100000):
    pc, c, steps = 0, {"a": a, "b": b}, 0
    while steps < limit:
        ins = prog[pc]
        if ins[0] == "halt":
            return True, c["a"], c["b"], steps
        if ins[0] == "inc":
            c[ins[1]] += 1; pc = ins[2]
        else:
            if c[ins[1]] > 0:
                c[ins[1]] -= 1; pc = ins[2]
            else:
                pc = ins[3]
        steps += 1
    return False, c["a"], c["b"], steps


P = lambda i: f"P{i}"
T = True


def at(p): return (T, "at", (p, p))


def prog_facts_AB(prog):
    f = {}
    for i, ins in enumerate(prog):
        f[("k_" + ins[0] + ("_" + ins[1] if ins[0] in ("inc", "dec") else ""), (P(i), P(i)))] = True
        if ins[0] == "jmp":
            f[("next", (P(i), P(ins[1])))] = True
        elif ins[0] == "inc":
            f[("next", (P(i), P(ins[2])))] = True
        elif ins[0] == "dec":
            f[("next_nz", (P(i), P(ins[2])))] = True
            f[("next_z", (P(i), P(ins[3])))] = True
    return f


# ---- 案A: 新しい個体（トークン）の鎖。1命令を2歩で書く
def verbs_A():
    vs = []
    for c in "ab":
        top, below, base = f"top_{c}", f"below_{c}", f"base_{c}"
        vs.append(Verb(f"inc_{c}_1", ["from", "to", "new"],
                       [(T, f"k_inc_{c}", ("from", "from")), (T, "at", ("from", "from")), (T, top, ("to", "to"))],
                       [(UNST, "at", ("from", "from")), (UNST, top, ("to", "to")), (T, top, ("new", "new")),
                        (T, below, ("new", "to")), (T, "mid_inc", ("from", "from"))], fresh=["new"]))
        vs.append(Verb(f"dec_{c}_nz_1", ["from", "to", "new"],
                       [(T, f"k_dec_{c}", ("from", "from")), (T, "at", ("from", "from")), (T, top, ("to", "to")),
                        (T, below, ("to", "new"))],
                       [(UNST, "at", ("from", "from")), (UNST, top, ("to", "to")), (T, top, ("new", "new")),
                        (UNST, below, ("to", "new")), (T, "mid_nz", ("from", "from"))]))
        vs.append(Verb(f"dec_{c}_z_1", ["from", "to"],
                       [(T, f"k_dec_{c}", ("from", "from")), (T, "at", ("from", "from")), (T, top, ("to", "to")),
                        (T, base, ("to", "to"))],
                       [(UNST, "at", ("from", "from")), (T, "mid_z", ("from", "from"))]))
    for m, nx in (("mid_inc", "next"), ("mid_nz", "next_nz"), ("mid_z", "next_z")):
        vs.append(Verb(f"goto_{m}", ["from", "to"],
                       [(T, m, ("from", "from")), (T, nx, ("from", "to"))],
                       [(UNST, m, ("from", "from")), (T, "at", ("to", "to"))]))
    vs.append(Verb("halt", ["from", "to"],
                   [(T, "k_halt", ("from", "from")), (T, "at", ("from", "from")), (T, "sink", ("to", "to"))],
                   [(UNST, "at", ("from", "from")), (T, "halted", ("to", "to"))]))
    return vs


def init_A(prog, a, b):
    f = prog_facts_AB(prog); f[("at", (P(0), P(0)))] = True
    f[("sink", ("Z", "Z"))] = True
    inds = [P(i) for i in range(len(prog))] + ["Z"]
    for c, v in (("a", a), ("b", b)):
        base = f"B{c}"; inds.append(base); f[(f"base_{c}", (base, base))] = True
        prev = base
        for k in range(v):
            t = f"t{c}{k}"; inds.append(t); f[(f"below_{c}", (t, prev))] = True; prev = t
        f[(f"top_{c}", (prev, prev))] = True
    return State(f, inds)


def read_A(st):
    out = []
    for c in "ab":
        top = next(x for (r, (x, _)), v in st.facts.items() if r == f"top_{c}" and v)
        n = 0
        while not st.facts.get((f"base_{c}", (top, top))):
            top = next(u for (r, (t, u)), v in st.facts.items() if r == f"below_{c}" and t == top and v); n += 1
        out.append(n)
    return out


# ---- 案B: あらかじめ作った数の個体（0..N）の鎖への指し示し。新しい個体を作らない。1命令を2歩で書く
def verbs_B():
    vs = []
    for c in "ab":
        val = f"val_{c}"
        vs.append(Verb(f"inc_{c}_1", ["from", "to", "new"],
                       [(T, f"k_inc_{c}", ("from", "from")), (T, "at", ("from", "from")), (T, val, ("to", "to")),
                        (T, "succ", ("to", "new"))],
                       [(UNST, "at", ("from", "from")), (UNST, val, ("to", "to")), (T, val, ("new", "new")),
                        (T, "mid_inc", ("from", "from"))]))
        vs.append(Verb(f"dec_{c}_nz_1", ["from", "to", "new"],
                       [(T, f"k_dec_{c}", ("from", "from")), (T, "at", ("from", "from")), (T, val, ("to", "to")),
                        (T, "succ", ("new", "to"))],
                       [(UNST, "at", ("from", "from")), (UNST, val, ("to", "to")), (T, val, ("new", "new")),
                        (T, "mid_nz", ("from", "from"))]))
        vs.append(Verb(f"dec_{c}_z_1", ["from", "to"],
                       [(T, f"k_dec_{c}", ("from", "from")), (T, "at", ("from", "from")), (T, val, ("to", "to")),
                        (T, "zero", ("to", "to"))],
                       [(UNST, "at", ("from", "from")), (T, "mid_z", ("from", "from"))]))
    for m, nx in (("mid_inc", "next"), ("mid_nz", "next_nz"), ("mid_z", "next_z")):
        vs.append(Verb(f"goto_{m}", ["from", "to"],
                       [(T, m, ("from", "from")), (T, nx, ("from", "to"))],
                       [(UNST, m, ("from", "from")), (T, "at", ("to", "to"))]))
    vs.append(Verb("halt", ["from", "to"],
                   [(T, "k_halt", ("from", "from")), (T, "at", ("from", "from")), (T, "sink", ("to", "to"))],
                   [(UNST, "at", ("from", "from")), (T, "halted", ("to", "to"))]))
    return vs


def init_B(prog, a, b, N):
    f = prog_facts_AB(prog); f[("at", (P(0), P(0)))] = True
    f[("sink", ("Z", "Z"))] = True
    inds = [P(i) for i in range(len(prog))] + ["Z"] + [f"N{k}" for k in range(N + 1)]
    f[("zero", ("N0", "N0"))] = True
    for k in range(N):
        f[("succ", (f"N{k}", f"N{k+1}"))] = True
    for c, v in (("a", a), ("b", b)):
        f[(f"val_{c}", (f"N{v}", f"N{v}"))] = True
    return State(f, inds)


def read_B(st):
    return [int(next(x for (r, (x, _)), v in st.facts.items() if r == f"val_{c}" and v)[1:]) for c in "ab"]


# ---- 案C: 位置を足せるとして（4個体まで）、1命令を1歩で書く（言語の拡張を仮定した参考）
def verbs_C():
    vs = []
    for c in "ab":
        top, below, base = f"top_{c}", f"below_{c}", f"base_{c}"
        vs.append(Verb(f"inc_{c}", ["from", "to", "new", "t"],
                       [(T, f"inc_{c}", ("from", "to")), (T, "at", ("from", "from")), (T, top, ("t", "t"))],
                       [(UNST, "at", ("from", "from")), (T, "at", ("to", "to")), (UNST, top, ("t", "t")),
                        (T, top, ("new", "new")), (T, below, ("new", "t"))], fresh=["new"]))
        vs.append(Verb(f"dec_{c}_nz", ["from", "to", "t", "u"],
                       [(T, f"dec_{c}_nz", ("from", "to")), (T, "at", ("from", "from")), (T, top, ("t", "t")),
                        (T, below, ("t", "u"))],
                       [(UNST, "at", ("from", "from")), (T, "at", ("to", "to")), (UNST, top, ("t", "t")),
                        (T, top, ("u", "u")), (UNST, below, ("t", "u"))]))
        vs.append(Verb(f"dec_{c}_z", ["from", "to", "t"],
                       [(T, f"dec_{c}_z", ("from", "to")), (T, "at", ("from", "from")), (T, top, ("t", "t")),
                        (T, base, ("t", "t"))],
                       [(UNST, "at", ("from", "from")), (T, "at", ("to", "to"))]))
    vs.append(Verb("halt", ["from", "to"],
                   [(T, "halt", ("from", "from")), (T, "at", ("from", "from")), (T, "sink", ("to", "to"))],
                   [(UNST, "at", ("from", "from")), (T, "halted", ("to", "to"))]))
    return vs


def init_C(prog, a, b):
    f = {}
    for i, ins in enumerate(prog):
        if ins[0] == "inc": f[(f"inc_{ins[1]}", (P(i), P(ins[2])))] = True
        elif ins[0] == "dec":
            f[(f"dec_{ins[1]}_nz", (P(i), P(ins[2])))] = True
            f[(f"dec_{ins[1]}_z", (P(i), P(ins[3])))] = True
        else: f[("halt", (P(i), P(i)))] = True
    st = init_A(prog, a, b)
    for k in [k for k in st.facts if k[0].startswith("k_") or k[0].startswith("next") or k[0] == "mid"]:
        del st.facts[k]
    st.facts.update(f)
    return st


# ---- 追加（結果を見たあと）: 案A に、飛び先が自分自身の命令を、飛び命令（jmp）を1つ挟んで書き直す変換。
# 理由: 束縛が互いに別の個体（runtime.binding: distinct）のため、from = to の歩（自分への飛び）は書けない。
def with_jmp(prog):
    out, extra = list(prog), []
    for i, ins in enumerate(prog):
        if ins[0] == "inc" and ins[2] == i:
            extra.append(("jmp", i)); out[i] = ("inc", ins[1], len(prog) + len(extra) - 1)
        elif ins[0] == "dec":
            nz, z = ins[2], ins[3]
            if nz == i:
                extra.append(("jmp", i)); nz = len(prog) + len(extra) - 1
            if z == i:
                extra.append(("jmp", i)); z = len(prog) + len(extra) - 1
            out[i] = ("dec", ins[1], nz, z)
    return out + extra


def verbs_A_jmp():
    vs = verbs_A()
    vs.append(Verb("jmp", ["from", "to"],
                   [(T, "k_jmp", ("from", "from")), (T, "at", ("from", "from")), (T, "next", ("from", "to"))],
                   [(UNST, "at", ("from", "from")), (T, "at", ("to", "to"))]))
    return vs
