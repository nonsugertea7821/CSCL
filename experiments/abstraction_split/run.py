#!/usr/bin/env python3
"""事前登録 README の手順 1〜4。使い方: python3 run.py <リポジトリのルート>"""
import sys, glob, json, statistics, itertools, os
import yaml
root = sys.argv[1] if len(sys.argv) > 1 else '.'
nodes = {}   # (domain, name) -> extends or None
uses = set()
for f in sorted(glob.glob(os.path.join(root, 'cscl/library/*/*.yaml'))):
    d = yaml.safe_load(open(f))
    dom = d['domain'] if isinstance(d['domain'], str) else d['domain'].get('name')
    for n, v in (d.get('nodes') or {}).items():
        nodes[(dom, n)] = v.get('extends') if isinstance(v, dict) else None
    for fa in (d.get('facts') or []):
        if isinstance(fa, dict) and fa.get('is') == 'v_use':
            uses.add((fa['from'], fa['to']))
doms = sorted({d for d, _ in nodes} | {a for a, _ in uses} | {b for _, b in uses})
# 推移閉包
clo = set(uses)
ch = True
while ch:
    ch = False
    for (a, b), (c, e) in itertools.product(list(clo), list(clo)):
        if b == c and (a, e) not in clo:
            clo.add((a, e)); ch = True
def resolve(dom, ref):
    if ref is None: return None, 'root'
    if not isinstance(ref, str): return None, 'nonstr'
    if '.' in ref:
        d, n = ref.split('.', 1)
        return ((d, n), 'ok') if (d, n) in nodes else (None, 'unresolved')
    if (dom, ref) in nodes: return (dom, ref), 'ok'
    c = [k for k in nodes if k[1] == ref]
    if len(c) == 1: return c[0], 'ok'
    return None, 'unresolved' if not c else 'ambiguous'
parent = {}; status = {}
for (dom, n), ex in nodes.items():
    p, s = resolve(dom, ex); parent[(dom, n)] = p; status[(dom, n)] = s
depth = {}
def dep(k, seen=()):
    if k in depth: return depth[k]
    p = parent[k]
    if p is None: r = 0
    elif k in seen: r = None
    else:
        q = dep(p, seen + (k,)); r = None if q is None else q + 1
    depth[k] = r; return r
for k in nodes: dep(k)
edges = {'same_domain': 0, 'child_uses_parent': 0, 'parent_uses_child': 0, 'unrelated': 0}
listing = []
for k, p in parent.items():
    if p is None: continue
    a, b = k[0], p[0]
    if a == b: c = 'same_domain'
    elif (a, b) in clo: c = 'child_uses_parent'
    elif (b, a) in clo: c = 'parent_uses_child'
    else: c = 'unrelated'
    edges[c] += 1
    if c in ('parent_uses_child', 'unrelated'):
        listing.append({'child': '%s.%s' % k, 'parent': '%s.%s' % p, 'class': c})
stat = {}
for s in status.values(): stat[s] = stat.get(s, 0) + 1
per = {}
for d in doms:
    ds = [depth[k] for k in nodes if k[0] == d and depth[k] is not None]
    if ds: per[d] = {'nodes': len([k for k in nodes if k[0] == d]), 'min': min(ds), 'median': statistics.median(ds), 'max': max(ds), 'set': sorted(set(ds))}
    else: per[d] = {'nodes': len([k for k in nodes if k[0] == d])}
overlap = {}
for a, b in itertools.combinations(doms, 2):
    if 'set' in per[a] and 'set' in per[b]:
        overlap['%s/%s' % (a, b)] = len(set(per[a]['set']) & set(per[b]['set']))
out = {'domains': doms, 'v_use': sorted(uses), 'v_use_closure': sorted(clo), 'nodes': len(nodes),
       'extends_resolution': stat, 'edges': edges, 'listing': listing, 'per_domain': per, 'depth_overlap': overlap}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results/abstraction.json'), 'w'), ensure_ascii=False, indent=1)
print(json.dumps({k: out[k] for k in ('nodes', 'extends_resolution', 'edges')}, ensure_ascii=False))
for d, v in per.items(): print(d, v)
print('listing', len(listing))
for x in listing[:40]: print(x)
print(overlap)
