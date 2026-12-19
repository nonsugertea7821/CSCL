"""（事前登録の手順 1・2）ノード・個体・関係を、構造から計算できる基準で分類して数える。"""
import sys, glob, os, json, collections, yaml
ROOT = sys.argv[1]; OUT = sys.argv[2]
lib = {}
for p in sorted(glob.glob(ROOT + "/cscl/library/*/*.yaml")):
    d = yaml.safe_load(open(p, encoding="utf-8")); lib[d["domain"]] = d
short = lambda x: str(x).split(".")[-1]
nodes = {}
for dom, d in lib.items():
    for k, v in (d.get("nodes") or {}).items(): nodes[k] = (dom, v if isinstance(v, dict) else {})
def ancestors(n, seen=()):
    v = nodes.get(n)
    if not v or n in seen: return set()
    e = v[1].get("extends"); out = set()
    for x in (e if isinstance(e, list) else [e] if e else []):
        x = short(x); out.add(x); out |= ancestors(x, seen + (n,))
    return out
TEMP = ("pre", "post", "always", "sometime")
cell = collections.defaultdict(list)
for n, (dom, v) in nodes.items():
    n1 = n == "occurrent" or "occurrent" in ancestors(n)
    n2 = any(k in v for k in TEMP); n3 = dom == "runtime"
    cell[(int(n1), int(n2), int(n3))].append(n)
inds = collections.Counter(); ind_disp = collections.Counter()
for dom, d in lib.items():
    for k, v in (d.get("individuals") or {}).items():
        if isinstance(v, dict):
            inds[v.get("is")] += 1; ind_disp[v.get("is")] += 1 if v.get("display") else 0
heads, atoms = set(), set()
for dom, d in lib.items():
    for f in d.get("facts") or []:
        if isinstance(f, dict) and f.get("is") in ("v_derive", "v_assume", "v_require") and isinstance(f.get("to"), dict):
            r = f["to"].get("is")
            atoms.add(r)
            if f["is"] == "v_derive": heads.add(r)
        if isinstance(f, dict) and isinstance(f.get("is"), str) and not f["is"].startswith("v_"): atoms.add(f["is"])
rel = {"導かれる関係（いずれかの法則の結論に出る）": len(heads), "導かれない関係": len(atoms - heads)}
res = {"nodes_total": len(nodes), "node_cells": {f"N1={a} N2={b} N3={c}": {"n": len(v), "examples": v[:5]} for (a, b, c), v in sorted(cell.items())},
       "individuals_by_is": dict(inds), "individuals_with_display": dict(ind_disp), "relations": rel,
       "dictionary_entries": {"ノード": sum(1 for _, (d, v) in nodes.items() if v.get("display")), "個体": sum(ind_disp.values())}}
json.dump(res, open(OUT, "w"), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False, indent=1))
