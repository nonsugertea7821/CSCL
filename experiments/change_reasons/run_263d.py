"""#263 の 4（README 追加 5）: R4 の候補を絞る。run_263c.py の読み込みを使う。"""
import collections, json, re, runpy
from pathlib import Path

G = runpy.run_path(str(Path(__file__).resolve().parent / "run_263c.py"))
pop, known, unk, withr, allc = G["pop"], G["known"], G["unk"], G["withr"], G["allc"]
HD = G["HD"]

df_cache = {}
def df(e, excl):
    rx = re.compile(r"(?<![a-z0-9_])" + re.escape(e) + r"(?![a-z0-9_])")
    return sum(1 for m in allc if m["hash"] != excl and rx.search(m["msg"]))

def score(c):
    sc = collections.defaultdict(float)
    for e in c["keys"]:
        rx = re.compile(r"(?<![a-z0-9_])" + re.escape(e) + r"(?![a-z0-9_])")
        d = df(e, c["hash"])
        if d == 0:
            continue
        for m in withr:
            if m["hash"] != c["hash"] and rx.search(m["msg"]):
                for r in m["reasons"]:
                    sc[r] += 1.0 / d
    return sc

res = {}
rows = []
for c in known:
    if not c["keys"]:
        continue
    sc = score(c)
    if sc:
        rows.append((c, sc))
res["validation_commits_with_candidates"] = len(rows)
base = sum(len(set(sc) & c["reasons"]) / len(sc) for c, sc in rows)
res["baseline_expected_hits"] = round(base, 2)
top_hits, ties, uniq_hits, uniq = 0.0, 0, 0, 0
small = small_hit = 0
for c, sc in rows:
    mx = max(sc.values())
    top = [r for r, v in sc.items() if abs(v - mx) < 1e-12]
    top_hits += len(set(top) & c["reasons"]) / len(top)
    if len(top) == 1:
        uniq += 1; uniq_hits += top[0] in c["reasons"]
    else:
        ties += 1
    if len(sc) <= 3:
        small += 1; small_hit += bool(set(sc) & c["reasons"])
res["top_score_expected_hits"] = round(top_hits, 2)
res["top_score_unique_commits"], res["top_score_unique_hits"], res["top_score_tied_commits"] = uniq, uniq_hits, ties
res["small_candidates_le3_commits"], res["small_candidates_le3_share"] = small, small_hit
u_uniq = u_cand = 0
for c in unk:
    if not c["keys"]:
        continue
    sc = score(c)
    if sc:
        u_cand += 1
        mx = max(sc.values()); top = [r for r, v in sc.items() if abs(v - mx) < 1e-12]
        u_uniq += len(top) == 1
res["unknown_library_with_candidates"], res["unknown_top_unique"] = u_cand, u_uniq
Path(__file__).resolve().parent.joinpath("results", "r5_check.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps(res, ensure_ascii=False, indent=1))
