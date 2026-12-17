"""#263 の 2（README 追加 3）: R3（隣の commit）の当たり方を、理由が分かっている commit で試す。"""
import collections, json, os, re, statistics, subprocess
from pathlib import Path

CMT = os.environ.get("CMT_DIR", "./cmt_clone")
ID = re.compile(r"\b(?:h|d|sys)_[a-z0-9_]+")
SUF = re.compile(r"_(before|after\d*)$")


def git(*a):
    return subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True).stdout


allc = []
for rec in git("log", "--no-merges", "--format=%x1e%H%x1f%ct%x1f%s%n%b%x1f", "--name-only").split("\x1e")[1:]:
    parts = rec.split("\x1f")
    h, ct, msg = parts[0], int(parts[1]), parts[2]
    files = [f for f in parts[3].split("\n") if f]
    allc.append({"hash": h, "ct": ct, "msg": msg, "files": files})
allc.reverse()
pos = {c["hash"]: i for i, c in enumerate(allc)}
for c in allc:
    c["r1"] = set(ID.findall(c["msg"]))
    r2 = set()
    for f in c["files"]:
        if not f.startswith("cscl/"):
            m = re.search(r"sys_[a-z0-9_]+", f.rsplit("/", 1)[-1])
            if m:
                r2.add(SUF.sub("", m.group(0)))
    c["r2"] = r2
    s = c["msg"].split("\n", 1)[0]
    c["kind"] = "観察の手順を登録" if s.startswith("観察の手順を登録") else ("exp:" if s.startswith("exp:") else "その他")

POP = set(git("log", "--no-merges", "--format=%H", "--", "cscl").split())
nonclaims = lambda c: any(f.startswith("cscl/") and f != "cscl/design/claims.yaml" for f in c["files"])
known = [c for c in allc if c["hash"] in POP and (c["r1"] | c["r2"]) and nonclaims(c)]
print("検証の母集団（理由あり、claims.yaml 以外を触る）", len(known))


def neigh(c, step):
    j = pos[c["hash"]] + step
    while 0 <= j < len(allc):
        if allc[j]["r1"]:
            return allc[j]
        j += step
    return None


def q(v):
    v = sorted(v)
    return statistics.quantiles(v, n=4) if len(v) > 1 else [v[0]] * 3


rows = []
for c in known:
    mine = c["r1"] | c["r2"]
    p, n = neigh(c, -1), neigh(c, +1)
    hp = bool(p and (p["r1"] & mine))
    hn = bool(n and (n["r1"] & mine))
    rows.append({"hash": c["hash"], "p": hp, "n": hn, "pg": abs(p["ct"] - c["ct"]) / 60 if p else None, "ng": abs(n["ct"] - c["ct"]) / 60 if n else None,
                 "pk": p["kind"] if p else None, "nk": n["kind"] if n else None})
N = len(rows)
res = {"known_commits": N, "prev_hit": sum(r["p"] for r in rows), "next_hit": sum(r["n"] for r in rows),
       "either_hit": sum(r["p"] or r["n"] for r in rows), "both_hit": sum(r["p"] and r["n"] for r in rows), "neither_hit": sum(not (r["p"] or r["n"]) for r in rows)}
# 間隔の四分位ごと
for side, g, k in (("prev", "pg", "p"), ("next", "ng", "n")):
    gaps = [r[g] for r in rows if r[g] is not None]
    a, b, c3 = q(gaps)
    bins = {f"≤{a:.1f}": [r for r in rows if r[g] is not None and r[g] <= a], f"{a:.1f}〜{b:.1f}": [r for r in rows if r[g] is not None and a < r[g] <= b],
            f"{b:.1f}〜{c3:.1f}": [r for r in rows if r[g] is not None and b < r[g] <= c3], f">{c3:.1f}": [r for r in rows if r[g] is not None and r[g] > c3]}
    res[f"{side}_by_gap_quartile_minutes"] = {k2: {"n": len(v), "hit": sum(r[k] for r in v)} for k2, v in bins.items()}
# 隣の題の型ごと
for side, kk, k in (("prev", "pk", "p"), ("next", "nk", "n")):
    d = collections.defaultdict(lambda: [0, 0])
    for r in rows:
        if r[kk]:
            d[r[kk]][0] += 1; d[r[kk]][1] += r[k]
    res[f"{side}_by_neighbor_kind"] = {k2: {"n": v[0], "hit": v[1]} for k2, v in d.items()}
# （結果を見たあとの追記。README 追加 3 の末尾）理由不明で claims.yaml 以外を触る commit への当てはめ: 直前の隣までの間隔を、上の四分位の境界で分ける。
HD = re.compile(r"\b(?:h|d)_[a-z0-9_]+")
unk = [c for c in allc if c["hash"] in POP and not HD.findall(c["msg"]) and not (c["r1"] | c["r2"]) and nonclaims(c)]
a, b, c3 = q([r["pg"] for r in rows if r["pg"] is not None])
cnt = collections.Counter()
for c in unk:
    p = neigh(c, -1)
    g = abs(p["ct"] - c["ct"]) / 60
    cnt["≤%.1f" % a if g <= a else ("%.1f〜%.1f" % (a, b) if g <= b else ("%.1f〜%.1f" % (b, c3) if g <= c3 else ">%.1f" % c3))] += 1
res["unknown_applied_prev_gap_bins"] = {"n": len(unk), **dict(cnt)}
Path(__file__).resolve().parent.joinpath("results", "r3_check.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps(res, ensure_ascii=False, indent=1))
