"""実験B（README.md の手順）。使い方: python run.py <出力ディレクトリ>
separate・define・decide・close・signatures・swap_ok は CMT@4c91897 の exp/experiments/sys_primitive_by_symmetry.py から写した。"""
import json
import sys
from collections import defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
BASE = ["exists", "refer", "depend", "part", "after", "involve"]
CORE = ["part", "after", "refer"]
TRANSITIVE = ["part", "after"]
SLOTS = ("from", "to", "new")


def load_library():
    c = yaml.safe_load((ROOT / "cscl.yaml").read_text(encoding="utf-8"))
    globs = [c["root"], *(c.get("library") or [])]
    docs = []
    for g in globs:
        for p in sorted(ROOT.glob(g)):
            d = yaml.safe_load(p.read_text(encoding="utf-8"))
            if isinstance(d, dict):
                docs.append((d.get("domain"), d))
    return docs


DOCS = load_library()
NODES = {}
KEYS = defaultdict(set)
for dom, d in DOCS:
    for sec in ("nodes", "individuals"):
        for k, v in (d.get(sec) or {}).items():
            KEYS[dom].add(k)
            if sec == "nodes" and isinstance(v, dict):
                NODES[f"{dom}.{k}"] = v
BY_KEY = defaultdict(list)
for q in NODES:
    BY_KEY[q.split(".", 1)[1]].append(q)


def name(x, dom):
    if isinstance(x, (dict, list)):
        return json.dumps(x, ensure_ascii=False, sort_keys=True)
    x = str(x)
    if "." not in x and x in KEYS.get(dom, ()):
        return f"{dom}.{x}"
    return x


def verb(v, dom):
    if not isinstance(v, str):
        return None
    for q in (v, f"{dom}.{v}", f"ontology.{v}"):
        if q in NODES:
            return q
    return BY_KEY[v][0] if len(BY_KEY[v]) == 1 else None


def holds(q, seen=()):
    n = NODES.get(q) or {}
    if n.get("holds"):
        return n["holds"]
    e = n.get("extends")
    r = verb(e, q.split(".", 1)[0]) if isinstance(e, str) else None
    return holds(r, seen + (q,)) if r and r not in seen else None


def world_L():
    rel = {b: set() for b in BASE}
    skipped = n_facts = 0
    for dom, d in DOCS:
        if dom != "ja_basic":
            continue
        for f in d.get("facts") or []:
            if not isinstance(f, dict):
                continue
            q = verb(f.get("is"), dom)
            h = holds(q) if q else None
            if not h:
                continue
            n_facts += 1
            for a in h:
                if a.get("is") not in rel or a.get("neg"):
                    continue
                ends = []
                for slot in ("from", "to"):
                    if slot not in a:
                        continue
                    if a[slot] not in ("from", "to"):
                        ends = None
                        break
                    v = f.get(a[slot])
                    ends.append([name(x, dom) for x in v] if isinstance(v, list) else [name(v, dom)])
                if not ends:
                    skipped += 1
                    continue
                if len(ends) == 1:
                    for x in ends[0]:
                        rel[a["is"]].add((x,))
                else:
                    for x in ends[0]:
                        for y in ends[1]:
                            rel[a["is"]].add((x, y))
    world = {x for r in rel.values() for t in r for x in t}
    return world, rel, {"n_facts_with_holds": n_facts, "n_atoms_skipped": skipped}


def world_D(fields):
    rel = {b: set() for b in BASE}
    world = set()
    n_nodes = n_neg = n_skip = 0
    d = dict(DOCS)["ja_basic"]
    for k, v in (d.get("nodes") or {}).items():
        if not isinstance(v, dict) or not any(v.get(f) for f in ("pre", "post", "holds")):
            continue
        n_nodes += 1
        for slot in SLOTS:
            if slot in ("from", "to") or v.get("new_kind"):
                pass
        for f in fields:
            for a in v.get(f) or []:
                if not isinstance(a, dict) or a.get("is") not in rel:
                    continue
                if a.get("neg"):
                    n_neg += 1
                    continue
                ends = [a[s] for s in ("from", "to") if s in a]
                if not ends or any(e not in SLOTS for e in ends):
                    n_skip += 1
                    continue
                t = tuple(f"ja_basic.{k}.{e}" for e in ends)
                rel[a["is"]].add(t)
                world.update(t)
    return world, rel, {"n_nodes": n_nodes, "n_neg_atoms_not_taken": n_neg, "n_atoms_skipped": n_skip}


def close(r):
    succ = defaultdict(set)
    for x, y in r:
        succ[x].add(y)
    out = set()
    for x in list(succ):
        seen, stack = set(), list(succ[x])
        while stack:
            y = stack.pop()
            if y not in seen:
                seen.add(y)
                stack.extend(succ.get(y, ()))
        out.update((x, y) for y in seen)
    return out


def signatures(world, rels):
    sig = {x: [] for x in world}
    for nm, r in rels.items():
        for t in r:
            if len(t) == 1:
                sig[t[0]].append((nm, "u"))
            else:
                x, y = t
                sig[x].append((nm, "o", y))
                sig[y].append((nm, "i", x))
    return {x: tuple(sorted(s)) for x, s in sig.items()}


def swap_ok(u, v, rels):
    p = {u: v, v: u}
    for r in rels.values():
        for t in r:
            if u in t or v in t:
                if tuple(p.get(z, z) for z in t) not in r:
                    return False
    return True


def separate(world, rels, x):
    others = {k: r for k, r in rels.items() if k != x}
    sig_o = signatures(world, others)
    sig_x = signatures(world, {x: rels[x]})
    groups = defaultdict(list)
    for e, s in sig_o.items():
        groups[s].append(e)
    found = []
    for s, es in groups.items():
        if len(es) < 2:
            continue
        by_x = defaultdict(list)
        for e in es:
            by_x[sig_x[e]].append(e)
        if len(by_x) < 2:
            continue
        cls = list(by_x.values())
        u, v = cls[0][0], cls[1][0]
        if swap_ok(u, v, others) and not swap_ok(u, v, {x: rels[x]}):
            found.append({"pair": [u, v], "isolated_in_others": len(s) == 0, "class_size": len(es)})
    return found


def define(world, rels, x):
    target = rels[x]
    others = {k: r for k, r in rels.items() if k != x and r}
    if x == "exists":
        cands = {"world": {(e,) for e in world}}
        for k, r in others.items():
            if all(len(t) == 2 for t in r):
                cands[f"dom({k})"] = {(a,) for a, _ in r}
                cands[f"rng({k})"] = {(b,) for _, b in r}
                cands[f"field({k})"] = cands[f"dom({k})"] | cands[f"rng({k})"]
            else:
                cands[k] = set(r)
        return [n for n, c in cands.items() if c == target]
    bin_ = {k: r for k, r in others.items() if all(len(t) == 2 for t in r)}
    base = dict(bin_)
    base.update({f"{k}^-1": {(b, a) for a, b in r} for k, r in bin_.items()})
    hits = [n for n, c in base.items() if c == target]
    names = list(base)
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            if base[a] | base[b] == target:
                hits.append(f"{a}|{b}")
            if base[a] & base[b] == target:
                hits.append(f"{a}&{b}")
    for a in names:
        succ = defaultdict(set)
        for p, q in base[a]:
            succ[p].add(q)
        for b in names:
            pred = defaultdict(set)
            for p, q in base[b]:
                pred[p].add(q)
            comp = {(p, r) for p, qs in succ.items() for q in qs for r in pred.get(q, ())}
            if comp == target:
                hits.append(f"{a};{b}")
    return hits


def decide(world, rels, x):
    sep = separate(world, rels, x)
    if sep:
        return {"answer": "separated", "n_separating_classes": len(sep),
                "n_non_isolated": sum(not s["isolated_in_others"] for s in sep), "examples": sep[:5]}
    d = define(world, rels, x)
    if d:
        return {"answer": "defined", "definitions": d}
    return {"answer": "undecided"}


def run(world, raw, info):
    closed = dict(raw)
    for k in TRANSITIVE:
        closed[k] = close(raw[k])
    out = {"info": {**info, "n_world": len(world), "atoms_raw": {k: len(v) for k, v in raw.items()},
                    "atoms_closed": {k: len(v) for k, v in closed.items()}}}
    for side, rels in (("closed", closed), ("raw", raw)):
        out[side] = {x: decide(world, rels, x) for x in BASE}
    out["core"] = {x: decide(world, {k: closed[k] for k in CORE + [x]}, x) for x in ("depend", "involve", "exists")}
    ans_c = {x: out["closed"][x]["answer"] for x in BASE}
    ans_r = {x: out["raw"][x]["answer"] for x in BASE}
    both = [x for x in BASE if ans_c[x] != "undecided" and ans_r[x] != "undecided"]
    ca = [out["core"][x]["answer"] for x in out["core"]]
    out["judgment_by_cmt_rule"] = {
        "h_primitive_by_symmetry": "support" if "undecided" not in ans_c.values() else "not_judged",
        "h_primitive_by_padoa": ("not_judged" if not both else "support" if all(ans_c[x] == ans_r[x] for x in both) else "refute"),
        "h_primitives_reduce_to_core": ("refute" if "separated" in ca else "support" if all(a == "defined" for a in ca) else "not_judged"),
    }
    out["summary"] = {"closed": ans_c, "raw": ans_r, "core": {x: out["core"][x]["answer"] for x in out["core"]}}
    return out


results = {}
for label, (w, r, i) in {"L": world_L(), "D1": world_D(("pre", "post", "holds")), "D2": world_D(("post", "holds"))}.items():
    results[label] = run(w, r, i)
    print(label, json.dumps(results[label]["summary"], ensure_ascii=False), "world", len(w), flush=True)
(OUT / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=1), encoding="utf-8")
