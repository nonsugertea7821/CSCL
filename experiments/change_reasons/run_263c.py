"""#263 の 3（README 追加 4）: R4（変えた要素の名前が、理由を持つ他の commit の題・本文に現れるか）。"""
import collections, json, os, re, statistics, subprocess
from pathlib import Path
import yaml

CMT = os.environ.get("CMT_DIR", "./cmt_clone")
ID = re.compile(r"\b(?:h|d|sys)_[a-z0-9_]+")
HD = re.compile(r"\b(?:h|d)_[a-z0-9_]+")
SUF = re.compile(r"_(before|after\d*)$")
MINLEN = 5


def git(*a):
    return subprocess.run(["git", "-C", CMT, *a], capture_output=True, text=True).stdout


def blob(rev, path):
    r = subprocess.run(["git", "-C", CMT, "show", f"{rev}:{path}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


allc = []
for rec in git("log", "--no-merges", "--format=%x1e%H%x1f%ct%x1f%s%n%b%x1f", "--name-only").split("\x1e")[1:]:
    parts = rec.split("\x1f")
    allc.append({"hash": parts[0], "ct": int(parts[1]), "msg": parts[2], "files": [f for f in parts[3].split("\n") if f]})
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
    c["reasons"] = c["r1"] | c["r2"]
POP = set(git("log", "--no-merges", "--format=%H", "--", "cscl").split())
nonclaims = lambda c: any(f.startswith("cscl/") and f != "cscl/design/claims.yaml" for f in c["files"])
pop = [c for c in allc if c["hash"] in POP]

J = lambda v: json.dumps(v, sort_keys=True, default=str)
Y = lambda s: (yaml.safe_load(s) or {}) if s else {}
for c in pop:
    keys = set()
    for f in c["files"]:
        if f.startswith("cscl/library/") and f.endswith(".yaml"):
            a, b = Y(blob(c["hash"] + "^", f)), Y(blob(c["hash"], f))
            if not isinstance(a, dict) or not isinstance(b, dict):
                continue
            for sec in set(a) | set(b):
                x, y = a.get(sec), b.get(sec)
                if isinstance(x, dict) or isinstance(y, dict):
                    x, y = x if isinstance(x, dict) else {}, y if isinstance(y, dict) else {}
                    for k in set(x) | set(y):
                        if J(x.get(k)) != J(y.get(k)) and isinstance(k, str) and len(k) >= MINLEN and re.fullmatch(r"[a-z0-9_]+", k):
                            keys.add(k)
    c["keys"] = keys

withr = [c for c in allc if c["reasons"]]


def candidates(c):
    cand, hits = set(), 0
    for e in c["keys"]:
        rx = re.compile(r"(?<![a-z0-9_])" + re.escape(e) + r"(?![a-z0-9_])")
        for m in withr:
            if m["hash"] != c["hash"] and rx.search(m["msg"]):
                cand |= m["reasons"]; hits += 1
    return cand


known = [c for c in pop if c["reasons"] and nonclaims(c)]
res = {"known": len(known), "known_with_library_yaml": sum(1 for c in known if c["keys"]), "min_key_length": MINLEN}
cov = hit = 0; sizes = []
for c in known:
    if not c["keys"]:
        continue
    cand = candidates(c)
    if cand:
        cov += 1; sizes.append(len(cand)); hit += bool(cand & c["reasons"])
res["known_with_candidates"], res["known_candidates_share_an_id"] = cov, hit
res["candidate_count_dist"] = dict(sorted(collections.Counter(sizes).items()))
res["candidate_count_median"] = statistics.median(sizes) if sizes else None
unk = [c for c in pop if not HD.findall(c["msg"]) and not c["reasons"] and nonclaims(c)]
res["unknown"] = len(unk)
res["unknown_with_library_yaml"] = sum(1 for c in unk if c["keys"])
def prev_gap(c):
    j = pos[c["hash"]] - 1
    while j >= 0:
        if allc[j]["r1"]:
            return abs(allc[j]["ct"] - c["ct"]) / 60
        j -= 1
    return None
withc = [(c, candidates(c)) for c in unk if c["keys"]]
res["unknown_with_candidates"] = sum(1 for c, k in withc if k)
res["unknown_with_candidates_prev_gap_le_8"] = sum(1 for c, k in withc if k and prev_gap(c) is not None and prev_gap(c) <= 8.0)
res["unknown_with_candidates_prev_gap_gt_8"] = sum(1 for c, k in withc if k and prev_gap(c) is not None and prev_gap(c) > 8.0)
res["unknown_prev_gap_gt_8"] = sum(1 for c in unk if (prev_gap(c) or 0) > 8.0)
res["unknown_library_yaml_prev_gap_gt_8"] = sum(1 for c in unk if c["keys"] and (prev_gap(c) or 0) > 8.0)
res["unknown_py_only"] = sum(1 for c in unk if not c["keys"])
Path(__file__).resolve().parent.joinpath("results", "r4_check.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")
print(json.dumps(res, ensure_ascii=False, indent=1))
