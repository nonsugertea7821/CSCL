"""変更理由の混在を、CMT の履歴で数える（README の手順）。CMT_DIR に CMT の複製（fetch.sh）。"""
import collections, json, os, re, statistics, subprocess, sys
from pathlib import Path
import yaml

CMT = os.environ.get("CMT_DIR", "./cmt_clone")
H, Dd = re.compile(r"\bh_[a-z0-9_]+"), re.compile(r"\bd_[a-z0-9_]+")


def git(*a):
    return subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True).stdout


def blob(rev, path):
    r = subprocess.run(["git", "-C", CMT, "show", f"{rev}:{path}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


out = git("log", "--no-merges", "--format=%H%x1f%ad%x1f%s%x1f%b%x1e", "--date=short", "--", "cscl")
commits = []
for rec in out.split("\x1e"):
    if not rec.strip():
        continue
    h, date, subj, body = rec.strip("\n").split("\x1f", 3)
    txt = subj + "\n" + body
    files = [f for f in git("show", "--name-only", "--format=", h, "--", "cscl").split("\n") if f]
    commits.append({"hash": h, "date": date, "subject": subj, "h": sorted(set(H.findall(txt))), "d": sorted(set(Dd.findall(txt))), "files": files})

def summarize(places):
    """places: {場所: [commit の索引]} → 場所ごとの (commit 数, 異なる h 数, 異なる d 数, 理由不明の commit 数)。"""
    rows = {}
    for p, idx in places.items():
        hs, ds, unk = set(), set(), 0
        for i in idx:
            c = commits[i]
            hs |= set(c["h"]); ds |= set(c["d"])
            unk += (not c["h"] and not c["d"])
        rows[p] = {"commits": len(idx), "h": len(hs), "d": len(ds), "unknown": unk}
    return rows


def dist(vals):
    vals = sorted(vals)
    q = statistics.quantiles(vals, n=4) if len(vals) >= 2 else [vals[0]] * 3
    return {"n": len(vals), "min": vals[0], "q1": q[0], "median": q[1], "q3": q[2], "max": vals[-1]}


# 場所 = ファイル
by_file = collections.defaultdict(list)
for i, c in enumerate(commits):
    for f in c["files"]:
        by_file[f].append(i)
file_rows = summarize(by_file)

# 場所 = 要素（library の YAML の、節の下の識別子）
by_elem, unreadable, yaml_commits = collections.defaultdict(list), 0, 0
for i, c in enumerate(commits):
    for f in c["files"]:
        if not (f.startswith("cscl/library/") and f.endswith(".yaml")):
            continue
        yaml_commits += 1
        try:
            new, old = blob(c["hash"], f), blob(c["hash"] + "^", f)
            Y = lambda s: (yaml.safe_load(s) or {}) if s else {}
            a, b = Y(old), Y(new)
        except Exception:
            unreadable += 1
            continue
        if not isinstance(a, dict) or not isinstance(b, dict):
            unreadable += 1
            continue
        for sec in set(a) | set(b):
            x, y = a.get(sec), b.get(sec)
            if isinstance(x, dict) or isinstance(y, dict):
                x, y = x if isinstance(x, dict) else {}, y if isinstance(y, dict) else {}
                for k in set(x) | set(y):
                    if json.dumps(x.get(k), sort_keys=True, default=str) != json.dumps(y.get(k), sort_keys=True, default=str):
                        by_elem[(f, sec, k)].append(i)
            elif json.dumps(x, sort_keys=True, default=str) != json.dumps(y, sort_keys=True, default=str):
                by_elem[(f, sec, "")].append(i)
elem_rows = summarize({"|".join(k): v for k, v in by_elem.items()})

# 理由ごとの場所の数
reason_files = {"h": collections.defaultdict(set), "d": collections.defaultdict(set)}
for c in commits:
    for kind in ("h", "d"):
        for r in c[kind]:
            reason_files[kind][r] |= set(c["files"])
reason_rows = {k: {r: len(fs) for r, fs in v.items()} for k, v in reason_files.items()}

top = lambda rows, key, n=15: sorted(rows.items(), key=lambda kv: -kv[1][key])[:n]
res = {"commits": len(commits), "commits_with_h": sum(1 for c in commits if c["h"]), "commits_with_d": sum(1 for c in commits if c["d"]),
       "commits_unknown": sum(1 for c in commits if not c["h"] and not c["d"]), "date_range": [min(c["date"] for c in commits), max(c["date"] for c in commits)],
       "files": len(file_rows), "file_stats": {k: dist([r[k] for r in file_rows.values()]) for k in ("commits", "h", "d")},
       "file_top_by_h": top(file_rows, "h"), "file_rows": file_rows,
       "elements": len(elem_rows), "element_rows": elem_rows, "yaml_commit_file_pairs": yaml_commits, "unreadable_pairs": unreadable,
       "element_stats": {k: dist([r[k] for r in elem_rows.values()]) for k in ("commits", "h", "d")} if elem_rows else {},
       "element_top_by_h": top(elem_rows, "h"), "element_top_by_commits": top(elem_rows, "commits"),
       "reasons_h": len(reason_rows["h"]), "reasons_d": len(reason_rows["d"]),
       "reason_h_stats_files": dist(list(reason_rows["h"].values())) if reason_rows["h"] else {}, "reason_d_stats_files": dist(list(reason_rows["d"].values())) if reason_rows["d"] else {},
       "reason_h_top_files": sorted(reason_rows["h"].items(), key=lambda kv: -kv[1])[:10], "reason_d_top_files": sorted(reason_rows["d"].items(), key=lambda kv: -kv[1])[:10]}
Path(__file__).resolve().parent.joinpath("results", "changes.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps({k: v for k, v in res.items() if k not in ("file_rows",)}, ensure_ascii=False)[:4500])


if "--extra" in sys.argv:
    ex = {}
    nc = [f for f in file_rows if f != "cscl/design/claims.yaml"]
    ex["files_excluding_claims"] = {f: file_rows[f] for f in nc}
    ex["h_per_commit"] = dict(sorted(collections.Counter(len(c["h"]) for c in commits).items()))
    multi = [c for c in commits if len([f for f in c["files"] if f != "cscl/design/claims.yaml"]) >= 2]
    lib = lambda c: any(f.startswith("cscl/library/") and f.endswith(".yaml") for f in c["files"])
    impl = lambda c: any(f.startswith("cscl/bootstrap/") and f.endswith(".py") for f in c["files"])
    ex["commits_nonclaims_files_ge2"] = len(multi)
    ex["commits_library_and_impl"] = sum(1 for c in commits if lib(c) and impl(c))
    ex["commits_library_only"] = sum(1 for c in commits if lib(c) and not impl(c))
    ex["commits_impl_only"] = sum(1 for c in commits if impl(c) and not lib(c))
    ex["commits_nonclaims_total"] = sum(1 for c in commits if any(f != "cscl/design/claims.yaml" for f in c["files"]))
    rf = collections.defaultdict(set)
    for c in commits:
        for r in c["h"]:
            rf[r] |= {f for f in c["files"] if f != "cscl/design/claims.yaml"}
    ex["h_nonclaims_places"] = dict(sorted(collections.Counter(len(v) for v in rf.values()).items()))
    ex["h_top_nonclaims_places"] = sorted(((r, len(v)) for r, v in rf.items()), key=lambda kv: -kv[1])[:10]
    Path(__file__).resolve().parent.joinpath("results", "extra.json").write_text(json.dumps(ex, ensure_ascii=False, indent=1), encoding="utf-8")
    print(json.dumps({k: v for k, v in ex.items() if k != "files_excluding_claims"}, ensure_ascii=False))
