"""実験O 手順3: 型検査器の strata と evaluate で候補A を評価し、probe 上で参照と比べる。
使い方: python run_n.py <作業ディレクトリ（nodes_<段>.json がある）> <段> <K> <出力する json> [probe の上限（大きいブロックから抽出する数。既定 4000）]"""
import collections, json, random, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(ROOT / "cscl/bootstrap/type_checker"))
D, stage, K, out = Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]), sys.argv[4]
CAP = int(sys.argv[5]) if len(sys.argv) > 5 else 4000   # 100000 なら、全候補対
sys.argv = sys.argv[:1]
import type_checker as tc  # noqa: E402
from encode_bin2 import encode_bin2 as encode_bin  # noqa: E402
from rules_light import VARS, rules  # noqa: E402

J = json.load(open(D / f"nodes_{stage}.json")); N, ref = J["N"], J["cls"]
ids, F0, H = encode_bin(N)
random.seed(0)
shape, refgroups = collections.defaultdict(list), collections.defaultdict(list)
for q, n in N.items():
    shape[json.dumps({k: ("R" if isinstance(v, str) and v in N else ("L", len(v)) if isinstance(v, list) else "D" if isinstance(v, dict) else v)
                      for k, v in n.items() if k not in ("display", "gloss")}, sort_keys=True, ensure_ascii=False, default=str)].append(ids[q])
for q, c in ref.items():
    refgroups[c].append(ids[q])
probes = set()
for g in refgroups.values():
    probes |= {(a, b) for a, b in [(a, b) for a in g for b in g] if a < b}
for g in shape.values():
    prs = [(a, b) for a in g for b in g if a < b]
    probes |= set(prs) if len(prs) <= 4000 else set(random.sample(prs, min(CAP, len(prs))))
items = list(F0) + [("probe", (a, b)) for a, b in sorted(probes)]
R = rules(K, H)
t0 = time.time()
st, bad = tc.strata(R)
res = {"stage": stage, "K": K, "H": H, "nodes": len(ids), "probes": len(probes), "cap": CAP, "rules": len(R),
       "relations": len({tc.atom(f)[1] for _, l in R for f in l["derive"]}), "strata_bad": bad, "n_strata": len(set(st.values())),
       "facts_in": len(items)}
print(json.dumps(res, ensure_ascii=False), flush=True)
if bad:
    json.dump(res, open(out, "w"), ensure_ascii=False, indent=1); sys.exit()
F = tc.Facts(items)
viol = tc.evaluate(R, F, VARS)
import resource
res["eval_s"] = round(time.time() - t0, 1)
res["peak_rss_mb"] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
res["violations"] = len(viol)
res["facts_by_rel"] = {k: len(v) for k, v in sorted(F.by.items(), key=lambda kv: -len(kv[1]))[:25]}
res["facts_out"] = sum(len(v) for v in F.by.values())
refid = {ids[q]: c for q, c in ref.items()}
ref_eq = {(a, b) for a, b in probes if refid[a] == refid[b]}
res["by_level"] = {}
for j in range(K + 1):
    eq = {(a, b) for a, b in F.by.get(f"cc_{j}", ()) if a < b}
    got = eq & probes
    res["by_level"][j] = {"rule_equal_on_probes": len(got), "ref_equal_on_probes": len(ref_eq), "disagree": len(got ^ ref_eq),
                          "rule_only": len(got - ref_eq), "ref_only": len(ref_eq - got)}
json.dump(res, open(out, "w"), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False))
