"""（追加 1）census.py の結果を見て足した基準。元の手順は変えず、結果を別ファイルに出す。
 N2': 時間の条件を、上位から継承した分も含めて持つ。N2a: 状態を変える条件（pre・post）だけを、継承も含めて持つ。
 R2: 関係の識別子を、(個体の種類が law_relation か、ノードか、どちらでもないか) × (いずれかの法則の v_derive の結論に出るか) で分ける。"""
import sys, glob, collections, json, yaml
ROOT, OUT = sys.argv[1], sys.argv[2]
lib = {}
for p in sorted(glob.glob(ROOT + "/cscl/library/*/*.yaml")):
    d = yaml.safe_load(open(p, encoding="utf-8")); lib[d["domain"]] = d
short = lambda x: str(x).split(".")[-1]
nodes = {k: (dom, v if isinstance(v, dict) else {}) for dom, d in lib.items() for k, v in (d.get("nodes") or {}).items()}
def ancestors(n, seen=()):
    v = nodes.get(n)
    if not v or n in seen: return set()
    e = v[1].get("extends"); out = set()
    for x in (e if isinstance(e, list) else [e] if e else []):
        x = short(x); out.add(x); out |= ancestors(x, seen + (n,))
    return out
def has(n, keys): return any(k in nodes[x][1] for x in ancestors(n) | {n} if x in nodes for k in keys)
cell = collections.defaultdict(list)
for n in nodes:
    n1 = n == "occurrent" or "occurrent" in ancestors(n)
    cell[(int(n1), int(has(n, ("pre", "post", "always", "sometime"))), int(has(n, ("pre", "post"))))].append(n)
res = {"nodes_by_N1_N2prime_N2a": {f"N1={a} N2'={b} N2a={c}": {"n": len(v), "examples": v[:6]} for (a, b, c), v in sorted(cell.items())}}
kind = {}
for dom, d in lib.items():
    for k, v in (d.get("individuals") or {}).items():
        if isinstance(v, dict): kind[k] = v.get("is")
heads = collections.Counter(); atoms = set()
for dom, d in lib.items():
    for f in d.get("facts") or []:
        if isinstance(f, dict) and f.get("is") in ("v_derive", "v_assume", "v_require") and isinstance(f.get("to"), dict):
            r = f["to"].get("is"); atoms.add(r)
            if f["is"] == "v_derive": heads[r] += 1
rel = collections.defaultdict(list)
for r in sorted(atoms):
    k = "個体 law_relation" if kind.get(r) == "law_relation" else "ノード" if r in nodes else "どちらでもない"
    rel[(k, "導かれる" if r in heads else "導かれない")].append(r)
res["relations_in_laws"] = {f"{a} / {b}": {"n": len(v), "examples": v[:8]} for (a, b), v in sorted(rel.items())}
lr = [k for k, v in kind.items() if v == "law_relation"]
res["law_relation_individuals"] = {"total": len(lr), "derived": sum(1 for r in lr if r in heads), "not_in_any_law_conclusion": [r for r in lr if r not in heads][:10]}
json.dump(res, open(OUT, "w"), ensure_ascii=False, indent=1); print(json.dumps(res, ensure_ascii=False, indent=1))
