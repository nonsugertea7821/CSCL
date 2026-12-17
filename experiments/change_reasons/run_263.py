"""#263: 理由不明の commit を、sys_ 識別子（R1）、同じ commit の exp/ のファイル（R2）、隣の commit（R3）から結びつける（README 追加 2）。"""
import collections, json, os, re, statistics, subprocess
from pathlib import Path
import yaml

CMT = os.environ.get("CMT_DIR", "./cmt_clone")
ID = re.compile(r"\b(?:h|d|sys)_[a-z0-9_]+")
HD = re.compile(r"\b(?:h|d)_[a-z0-9_]+")
SUF = re.compile(r"_(before|after\d*)$")


def git(*a):
    return subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True).stdout


def blob(rev, path):
    r = subprocess.run(["git", "-C", CMT, "show", f"{rev}:{path}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


# 全履歴（非マージ）。git の出力は新しい順なので、古い順に並べ直す。
allc = []
for rec in git("log", "--no-merges", "--format=%x1e%H%x1f%ct%x1f%s%n%b%x1f", "--name-only").split("\x1e")[1:]:
    head, _, files = rec.partition("\x1f")[0], None, rec.split("\x1f", 3)[-1]
    h, ct, rest = rec.split("\x1f")[0], rec.split("\x1f")[1], rec.split("\x1f")[2]
    msg = rec.split("\x1f", 2)[2].rsplit("\x1f", 1)[0]
    files = [f for f in rec.rsplit("\x1f", 1)[1].split("\n") if f]
    allc.append({"hash": h, "ct": int(ct), "msg": msg, "files": files})
allc.reverse()
pos = {c["hash"]: i for i, c in enumerate(allc)}
for c in allc:
    c["r1"] = sorted(set(ID.findall(c["msg"])))
    r2 = set()
    for f in c["files"]:
        if f.startswith("cscl/"):
            continue
        m = re.search(r"sys_[a-z0-9_]+", f.rsplit("/", 1)[-1])
        if m:
            r2.add(SUF.sub("", m.group(0)))
    c["r2"] = sorted(r2)

# 母集団は、手順 1 と同じ `git log --no-merges -- cscl`（履歴の単純化で、側枝の同一の木の commit は含まれない）。
POP = set(git("log", "--no-merges", "--format=%H", "--", "cscl").split())
extra = [c for c in allc if any(f.startswith("cscl/") for f in c["files"]) and c["hash"] not in POP]
cs = [c for c in allc if c["hash"] in POP]
for c in cs:
    c["cfiles"] = [f for f in c["files"] if f.startswith("cscl/")]
    c["unknown_hd"] = not HD.findall(c["msg"])
    c["reasons"] = sorted(set(c["r1"]) | set(c["r2"]))
print("cscl/ を触る非マージ commit", len(cs))

unk = [c for c in cs if c["unknown_hd"]]
res = {"commits": len(cs), "unknown_hd": len(unk), "extra_cscl_commits_outside_population": len(extra), "extra_subjects": [c["msg"].split("\n")[0][:60] for c in extra]}
res["unknown_with_r1_sys"] = sum(1 for c in unk if c["r1"])
res["unknown_with_r2"] = sum(1 for c in unk if c["r2"])
res["unknown_with_r1_or_r2"] = sum(1 for c in unk if c["reasons"])
nonclaims = lambda c: any(f != "cscl/design/claims.yaml" for f in c["cfiles"])
res["unknown_nonclaims"] = sum(1 for c in unk if nonclaims(c))
res["unknown_nonclaims_with_r1_or_r2"] = sum(1 for c in unk if nonclaims(c) and c["reasons"])


def neighbor(c, step):
    i, gaps = pos[c["hash"]], 0
    j = i + step
    while 0 <= j < len(allc):
        if allc[j]["r1"]:
            return allc[j], abs(allc[j]["ct"] - c["ct"]) / 60, abs(j - i) - 1
        j += step
    return None, None, None


pairs, prevd, nextd, agree, both = [], [], [], 0, 0
rem = [c for c in unk if not c["reasons"]]
res["unknown_without_r1_r2"] = len(rem)
for c in rem:
    p, pg, pn = neighbor(c, -1)
    n, ng, nn = neighbor(c, +1)
    c["r3p"], c["r3n"] = (p["r1"] if p else []), (n["r1"] if n else [])
    if p: prevd.append((pg, pn))
    if n: nextd.append((ng, nn))
    if p and n:
        both += 1
        agree += (set(p["r1"]) & set(n["r1"]) != set())
def dist(v):
    v = sorted(v)
    if not v: return {}
    q = statistics.quantiles(v, n=4) if len(v) > 1 else [v[0]] * 3
    return {"n": len(v), "min": round(v[0], 1), "q1": round(q[0], 1), "median": round(q[1], 1), "q3": round(q[2], 1), "max": round(v[-1], 1)}
res["r3_prev"] = {"count": len(prevd), "gap_minutes": dist([x[0] for x in prevd]), "commits_between": dist([x[1] for x in prevd])}
res["r3_next"] = {"count": len(nextd), "gap_minutes": dist([x[0] for x in nextd]), "commits_between": dist([x[1] for x in nextd])}
res["r3_both"] = both
res["r3_both_share_an_id"] = agree
res["r3_both_identical_sets"] = sum(1 for c in rem if c["r3p"] and c["r3n"] and set(c["r3p"]) == set(c["r3n"]))
res["unknown_without_r1_r2_nonclaims"] = sum(1 for c in rem if nonclaims(c))
res["unknown_without_r1_r2_nonclaims_with_r3_prev"] = sum(1 for c in rem if nonclaims(c) and c["r3p"])
res["unknown_without_r1_r2_nonclaims_with_r3_next"] = sum(1 for c in rem if nonclaims(c) and c["r3n"])


def summarize(places, key="reasons"):
    rows = {}
    for p, idx in places.items():
        s, unk_n = set(), 0
        for i in idx:
            s |= set(cs[i][key]); unk_n += (not cs[i][key])
        rows[p] = {"commits": len(idx), "reasons": len(s), "h": sum(r.startswith("h_") for r in s), "d": sum(r.startswith("d_") for r in s), "sys": sum(r.startswith("sys_") for r in s), "unknown": unk_n}
    return rows


by_file = collections.defaultdict(list)
for i, c in enumerate(cs):
    for f in c["cfiles"]:
        by_file[f].append(i)
files_all = summarize(by_file)
files_nc = {f: v for f, v in files_all.items() if f != "cscl/design/claims.yaml"}
res["files"] = files_all
res["file_reasons_nonclaims_top"] = sorted(files_nc.items(), key=lambda kv: -kv[1]["reasons"])[:12]
res["nonclaims_commits_without_reasons"] = sum(1 for c in cs if nonclaims(c) and not c["reasons"])
res["nonclaims_commits"] = sum(1 for c in cs if nonclaims(c))

# R3 を足した場合（別の列）
for c in cs:
    c["reasons_r3"] = sorted(set(c["reasons"]) | set(c.get("r3p", [])))
fr3 = summarize(by_file, "reasons_r3")
res["files_with_r3"] = {f: v for f, v in fr3.items() if f != "cscl/design/claims.yaml"}

# 理由ごとの触った場所（ファイル、claims.yaml を除く）
rf = collections.defaultdict(set)
for c in cs:
    for r in c["reasons"]:
        rf[r] |= {f for f in c["cfiles"] if f != "cscl/design/claims.yaml"}
kinds = {"h": collections.Counter(), "d": collections.Counter(), "sys": collections.Counter()}
for r, v in rf.items():
    kinds[r.split("_")[0]][len(v)] += 1
res["reason_places_nonclaims"] = {k: dict(sorted(v.items())) for k, v in kinds.items()}
res["reason_top_places"] = sorted(((r, len(v)) for r, v in rf.items()), key=lambda kv: -kv[1])[:12]
res["sys_reasons"] = sum(1 for r in rf if r.startswith("sys_"))

# 要素（library の YAML）
by_elem = collections.defaultdict(list)
for i, c in enumerate(cs):
    for f in c["cfiles"]:
        if not (f.startswith("cscl/library/") and f.endswith(".yaml")):
            continue
        Y = lambda s: (yaml.safe_load(s) or {}) if s else {}
        a, b = Y(blob(c["hash"] + "^", f)), Y(blob(c["hash"], f))
        if not isinstance(a, dict) or not isinstance(b, dict):
            continue
        for sec in set(a) | set(b):
            x, y = a.get(sec), b.get(sec)
            J = lambda v: json.dumps(v, sort_keys=True, default=str)
            if isinstance(x, dict) or isinstance(y, dict):
                x, y = x if isinstance(x, dict) else {}, y if isinstance(y, dict) else {}
                for k in set(x) | set(y):
                    if J(x.get(k)) != J(y.get(k)):
                        by_elem[(f, sec, k)].append(i)
            elif J(x) != J(y):
                by_elem[(f, sec, "")].append(i)
er = summarize({"|".join(k): v for k, v in by_elem.items()})
res["elements"] = len(er)
res["elements_reasons_ge1"] = sum(1 for v in er.values() if v["reasons"] >= 1)
res["elements_reasons_ge2"] = sum(1 for v in er.values() if v["reasons"] >= 2)
res["elements_no_reason"] = sum(1 for v in er.values() if v["reasons"] == 0)
res["elements_commits_ge2"] = sum(1 for v in er.values() if v["commits"] >= 2)
res["elements_top_reasons"] = sorted(er.items(), key=lambda kv: -kv[1]["reasons"])[:10]
res["element_reasons_dist"] = dict(sorted(collections.Counter(v["reasons"] for v in er.values()).items()))
Path(__file__).resolve().parent.joinpath("results", "linked.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps({k: v for k, v in res.items() if k not in ("files", "files_with_r3")}, ensure_ascii=False)[:6000])
