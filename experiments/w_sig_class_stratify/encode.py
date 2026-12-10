"""実験M 手順2: N を関係の文（clingo の事実）に符号化する。
対象（辞書・リスト）、リテラル、他ノードへの参照に整数の番号を付ける。
node(a)       ノード a。 obj(a,o) ノード a の式の本体（表示語と注釈を除く辞書）の対象 o。
dict(o) / lst(o)   辞書・リストの対象。 key(o,k) 辞書 o の鍵 k。 child(o,k,t) 辞書 o の鍵 k の値 t。
el(o,t)       リスト o の要素 t。 len(o,n) リストの長さ。
lit(t,v)      リテラル t（値 v を、JSON 文字列の番号にしたもの）。 refto(t,a) ノード a への参照 t。
hgt(t,h)      項 t の高さ（リテラル・参照は0、空でない辞書・リストは、子の高さの最大 + 1、空は0）。"""
import json

DROP = ("display", "gloss")


def encode(N):
    ids = {q: i + 1 for i, q in enumerate(sorted(N))}   # ノード a の番号
    nxt = [len(ids) + 1]
    fresh = lambda: (nxt.__setitem__(0, nxt[0] + 1), nxt[0] - 1)[1]
    lits, refs, keys, facts, height = {}, {}, {}, [], {}

    def intern(d, x):
        if x not in d:
            d[x] = fresh()
        return d[x]

    def term(x):
        if isinstance(x, str) and x in N:
            t = intern(refs, x)
            facts.append(f"refto({t},{ids[x]}).")
            height[t] = 0
            return t
        if isinstance(x, dict):
            o = fresh()
            facts.append(f"dict({o}).")
            hs = []
            for k, v in x.items():
                kk = intern(keys, k)
                facts.append(f"key({o},{kk}).")
                c = term(v)
                facts.append(f"child({o},{kk},{c}).")
                hs.append(height[c])
            height[o] = (max(hs) + 1) if hs else 0
            return o
        if isinstance(x, list):
            o = fresh()
            facts.append(f"lst({o}). len({o},{len(x)}).")
            hs = []
            for v in x:
                c = term(v)
                facts.append(f"el({o},{c}).")
                hs.append(height[c])
            height[o] = (max(hs) + 1) if hs else 0
            return o
        t = intern(lits, json.dumps(x, ensure_ascii=False, default=str))
        facts.append(f"lit({t}).")
        height[t] = 0
        return t

    for q in sorted(N):
        o = term({k: v for k, v in N[q].items() if k not in DROP})
        facts.append(f"node({ids[q]}). obj({ids[q]},{o}).")
    for t, h in height.items():
        facts.append(f"hgt({t},{h}).")
    facts = sorted(set(facts))
    return ids, facts, max(height.values())
