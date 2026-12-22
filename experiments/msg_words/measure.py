import re, sys, pathlib, collections, io, contextlib

here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "msg_cover"))
with contextlib.redirect_stdout(io.StringIO()):
    import measure as base

term = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*|[\u4e00-\u9fff\u3005]+|[\u30a1-\u30fa\u30fc]+")
cand = {t: frozenset(term.findall(re.sub(r"\{\d+\}", " ", base.template[t]))) for t in base.ids}
a = {t: (base.a[t], cand[t]) for t in base.ids}
size = collections.Counter(a.values())
freq = collections.Counter(w for v in cand.values() for w in v)
(here / "results").mkdir(exist_ok=True)
(here / "results" / "terms.txt").write_text("".join(f"{n}\t{w}\n" for w, n in sorted(freq.items(), key=lambda x: (-x[1], x[0]))))
print("terms", len(freq))
print("unique", sum(size[v] == 1 for v in a.values()))
print("distinct", len(size))
print("empty", sum(not v[0] and not v[1] for v in a.values()))
print("largest", max(size.values()))
for v, n in size.items():
    if n > 1:
        print("same", [t for t in base.ids if a[t] == v])
