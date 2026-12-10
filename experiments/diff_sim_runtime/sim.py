"""実行器 runtime.py の書き換えの意味論の写し（動詞の pre・post、from・to・new の位置、束縛は互いに別の個体）。
法則の検査は含めない。世界は closed_world（述べていない文は偽）。"""
UNST = "unstated"


class Verb:
    def __init__(self, name, positions, pre, post, fresh=()):
        self.name, self.positions, self.pre, self.post, self.fresh = name, tuple(positions), pre, post, tuple(fresh)


class State:
    def __init__(self, facts, inds):
        self.facts, self.inds, self.nfresh = dict(facts), list(inds), 0

    def holds(self, reading, rel, args):
        key = (rel, args)
        if reading == UNST:
            return key not in self.facts
        return self.facts.get(key, False) == reading   # closed_world: 述べていない文は偽

    def stated(self, rel, args):
        return (rel, args) in self.facts


def enabled(verbs, st, distinct=True):
    """成り立つ（pre がすべて成り立つ）動詞の束縛を、すべて返す。fresh の位置は、新しい名前を1つ当てる。"""
    out = []
    for v in verbs:
        def rec(i, b):
            if i == len(v.positions):
                out.append((v, dict(b)))
                return
            p = v.positions[i]
            cands = [f"_n{st.nfresh}_{p}"] if p in v.fresh else st.inds
            for c in cands:
                if distinct and c in b.values():
                    continue            # 束縛は互いに別の個体（runtime.binding: distinct）
                b[p] = c
                ok = all(st.holds(r, rel, tuple(b[a] for a in args))
                         for r, rel, args in v.pre if all(a in b for a in args))
                if ok:
                    rec(i + 1, b)
                del b[p]
        rec(0, {})
    return out


def apply(v, b, st):
    """pre に述べていない文の真偽（既定の値）を使った歩かを返す（使った: True）。"""
    used_default = any(r is not UNST and r is False and not st.stated(rel, tuple(b[a] for a in args))
                       for r, rel, args in v.pre)
    for r, rel, args in v.post:
        key = (rel, tuple(b[a] for a in args))
        if r == UNST:
            st.facts.pop(key, None)
        else:
            st.facts[key] = r
    for p in v.fresh:
        st.inds.append(b[p])
    st.nfresh += 1
    return used_default
