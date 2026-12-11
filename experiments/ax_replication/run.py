"""実験G（issue #56）: 軸を使うノードが多い世界で、AU・AW の測定を再現する。
使い方: python3 -I experiments/ax_replication/run.py [CMT のルート]   結果は results/summary.json。判定はしない。"""
import collections, json, os, random, shutil, subprocess, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
LIB = HERE / "lib"
CMT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "/home/user/cmt")
VERBS = ["v_measure", "v_depend"]; WITHS = ["process", "person", "magnitude"]
AXES10 = ["count", "amount", "ratio", "order", "yen", "sai", "cm", "people", "days", "hours"]
ANCHOR = "  money: {display: 金額（円）, extends: magnitude, mod: {of: [v_measure, from], with: process}, axis: yen}\n"
ALPHA = {"one_structure", "single", "monotone"}
BETA = ALPHA | {"one_name", "specific", "at_axis", "narrow_from", "narrow_to"}

def make_root(n, seed):
    d = tempfile.mkdtemp(prefix="axrep_")
    for item in ("cscl.yaml", "cscl"):
        s = os.path.join(CMT, item)
        (shutil.copytree(s, os.path.join(d, item), ignore=shutil.ignore_patterns("__pycache__")) if os.path.isdir(s) else shutil.copy(s, os.path.join(d, item)))
    os.makedirs(os.path.join(d, "exp"))
    for sub in ("src", "tests", "experiments"):
        shutil.copytree(os.path.join(CMT, "exp", sub), os.path.join(d, "exp", sub), ignore=shutil.ignore_patterns("__pycache__"))
    if n:
        rng = random.Random(seed); lines = []
        for i in range(n):
            v, w, a = rng.choice(VERBS), rng.choice(WITHS), rng.choice(AXES10)
            lines.append(f"  syn_{i}: {{display: 合成{i}, extends: magnitude, mod: {{of: [{v}, from], with: {w}}}, axis: {a}}}\n")
        p = os.path.join(d, "exp/src/subj.yaml"); s = open(p, encoding="utf-8").read(); assert ANCHOR in s
        open(p, "w", encoding="utf-8").write(s.replace(ANCHOR, ANCHOR + "".join(lines), 1))
    return d
def run_lib(script, args, outname):
    (LIB / "results").mkdir(exist_ok=True)
    p = LIB / "results" / outname
    if p.exists(): p.unlink()
    r = subprocess.run([sys.executable, "-I", str(LIB / script), *args], capture_output=True, text=True, cwd=str(LIB))
    return json.loads(p.read_text(encoding="utf-8")) if p.exists() else {"error": (r.stderr or r.stdout)[-400:]}
def au_digest(au):
    out = {}
    for w, m in au.items():
        out[w] = {"nodes": m["nodes"], "axes": m["axes"], "users": {a: len(u) for a, u in m["users"].items() if u}, "pairs_S": m["pairs_S"],
                  "forms": {f: {"axis_tokens": r["axis_tokens"], "lost_vs_S_n": r["lost_vs_S_n"], "gained_vs_S_n": r["gained_vs_S_n"], "concept_pairs": r["concept_pairs"],
                                "refined": {a: v["refined"] for a, v in r["per_axis"].items() if v["refined"]}} for f, r in m["forms"].items()}}
    return out
def replay(al2):
    s = collections.Counter(); rows = al2["rows"]; s["variants"] = len(rows)
    for r in rows:
        bl = {k.replace("法則 ", "") for k in r.get("new_violations", {})}
        s["no_violation"] += (not bl); s["alpha_rejects"] += bool(bl & ALPHA); s["beta_rejects"] += bool(bl & BETA)
        s["beta_only_over_alpha"] += bool(bl & BETA) and not (bl & ALPHA); s["only_other_laws"] += bool(bl) and not (bl & BETA)
    return dict(s), al2["baseline_errors"]

if __name__ == "__main__":
    out = {"worlds": {}}
    for name, (n, seed) in {"R0": (0, 0), "R60": (60, 1), "R300": (300, 2)}.items():
        d = make_root(n, seed); print(name, d, flush=True)
        au = run_lib("au_run.py", [d], "summary.json"); out["worlds"][name] = {"au": au_digest(au) if "error" not in au else au}
        if name == "R0":
            rec = json.loads((LIB / "au_summary_recorded.json").read_text(encoding="utf-8"))
            out["au_reproduces_recorded"] = (au == rec)
        al = run_lib("al_run.py", ["al2", d], "al2.json")
        if "error" in al: out["worlds"][name]["al2"] = al
        else:
            rp, be = replay(al); out["worlds"][name]["al2"] = {"replay": rp, "baseline_errors": be}
            if name == "R0":
                rec = json.loads((LIB / "al2_recorded.json").read_text(encoding="utf-8"))
                out["al2_reproduces_recorded"] = [r.get("new_violations") for r in al["rows"]] == [r.get("new_violations") for r in rec["rows"]]
        shutil.rmtree(d, ignore_errors=True)
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "summary.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
