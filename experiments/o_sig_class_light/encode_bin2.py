"""実験N 手順1: N を、引数が2つ以下の関係の文に符号化する（型検査器の Facts に入れる形: (関係, (引数,...))）。
関係（実験N に hx_h を足した）: node(a) obj(a,o) dict(o) lst(o) lit(t) refto(t,a) key(o,k) slot(o,s) skey(s,k) sval(s,t)
      kv(o,p) pk(p,k) plit(p) el(o,t) len(o,n) hle_h(t)（項 t の高さが h 以下）"""
import json

DROP = ("display", "gloss")


def encode_bin2(N):
    ids = {q: i + 1 for i, q in enumerate(sorted(N))}
    nxt = [len(ids) + 1]
    fresh = lambda: (nxt.__setitem__(0, nxt[0] + 1), nxt[0] - 1)[1]
    lits, refs, keys, pairs, F, height = {}, {}, {}, {}, set(), {}
    litset = set()
    add = lambda rel, *xs: F.add((rel, tuple(xs)))

    def intern(d, x):
        if x not in d:
            d[x] = fresh()
        return d[x]

    def term(x):
        if isinstance(x, str) and x in N:
            t = intern(refs, x)
            add("refto", t, ids[x]); height[t] = 0
            return t
        if isinstance(x, dict):
            o = fresh(); add("dict", o); hs = []
            for k, v in x.items():
                kk = intern(keys, k); add("key", o, kk)
                c = term(v)
                s = fresh(); add("slot", o, s); add("skey", s, kk); add("sval", s, c)
                if c in litset:     # リテラルの値は、(鍵, 値) の組の対象にも写す
                    p = intern(pairs, (kk, c)); add("kv", o, p); add("pk", p, kk); add("plit", p)
                hs.append(height[c])
            height[o] = (max(hs) + 1) if hs else 0
            return o
        if isinstance(x, list):
            o = fresh(); add("lst", o); add("len", o, len(x)); hs = []
            for v in x:
                c = term(v); add("el", o, c); hs.append(height[c])
            height[o] = (max(hs) + 1) if hs else 0
            return o
        t = intern(lits, json.dumps(x, ensure_ascii=False, default=str))
        add("lit", t); height[t] = 0; litset.add(t)
        return t

    for q in sorted(N):
        o = term({k: v for k, v in N[q].items() if k not in DROP})
        add("node", ids[q]); add("obj", ids[q], o)
    H = max(height.values())
    for t, h in height.items():
        add(f"hx_{h}", t)
        for k in range(h, H + 1):
            add(f"hle_{k}", t)
    return ids, F, H
