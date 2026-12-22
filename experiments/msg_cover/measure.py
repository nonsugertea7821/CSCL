import re, pathlib, collections, yaml

root = pathlib.Path(__file__).resolve().parents[2]
load = lambda p: yaml.load((root / p).read_text(), Loader=yaml.CSafeLoader)
dic = load("cscl/library/ja_dict/ja_dict.yaml")
msg = load("cscl/toolchain/tcmsg/tcmsg.yaml")
ids = sorted(k for k in msg["individuals"] if k.startswith("tcerr_"))
text = {k: v["val"]["text"] for k, v in dic["individuals"].items() if v.get("is") == "word"}
refs = [(f["from"], f["to"]) for f in dic["facts"] if f.get("is") == "v_refer"]
template = {t: text[w] for w, t in refs if t in ids}
lex = collections.defaultdict(set)
for w, t in refs:
    if not t.startswith("tcerr_") and len(text[w]) >= 2 and "{" not in text[w]:
        lex[text[w]].add(t)
words = sorted(lex, key=len, reverse=True)

def assign(s):
    out, i = set(), 0
    s = re.sub(r"\{\d+\}", "\0", s)
    while i < len(s):
        w = next((w for w in words if s.startswith(w, i)), None)
        if w:
            out |= lex[w]
            i += len(w)
        else:
            i += 1
    return frozenset(out)

a = {t: assign(template[t]) for t in ids}
size = collections.Counter(a.values())
print("violations", len(ids))
print("empty", sum(not v for v in a.values()))
print("distinct", len(size))
print("shared", sum(size[v] > 1 for v in a.values()))
print("largest", max(size.values()))
