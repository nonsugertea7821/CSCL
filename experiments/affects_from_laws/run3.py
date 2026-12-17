#!/usr/bin/env python3
"""追加 2。使い方: python3 -I run3.py <リポジトリのルート>"""
import sys, glob, json, os, collections
import yaml
root = sys.argv[1] if len(sys.argv) > 1 else '.'
files = sorted(glob.glob(os.path.join(root, 'cscl/library/*/*.yaml')))
ext = {}; LAW = {}
def rels(x, out):
    if isinstance(x, dict):
        v = x.get('is')
        if isinstance(v, str): out.add(v)
        for k, y in x.items():
            if k != 'is': rels(y, out)
    elif isinstance(x, list):
        for y in x: rels(y, out)
for f in files:
    d = yaml.safe_load(open(f))
    dom = d['domain'] if isinstance(d['domain'], str) else d['domain'].get('name')
    for n, v in (d.get('nodes') or {}).items():
        if isinstance(v, dict) and isinstance(v.get('extends'), str): ext.setdefault(n, v['extends'].split('.')[-1])
    for n, v in (d.get('individuals') or {}).items():
        if isinstance(v, dict) and v.get('is') == 'law_rule': LAW[n] = {'domain': dom, 'prem': set(), 'head': set()}
for f in files:
    d = yaml.safe_load(open(f))
    for fa in (d.get('facts') or []):
        if isinstance(fa, dict) and fa.get('is') in ('v_assume', 'v_derive', 'v_require') and fa.get('from') in LAW:
            s = set(); rels(fa.get('to'), s)
            LAW[fa['from']]['prem' if fa['is'] == 'v_assume' else 'head'] |= s
NOT = {'from', 'to', 'new', 'neg'}
def parent(n): return ext.get(n, n)
def root_of(n):
    seen = set()
    while n in ext and n not in seen: seen.add(n); n = ext[n]
    return n
def kinds(names, g):
    return frozenset(g(n.split('.')[-1]) for n in names if n not in NOT and not n.startswith('var'))
out = {'laws': len(LAW), 'forms': {}}
for gn, g in (('parent', parent), ('root', root_of)):
    for fn, f in (('H', lambda l: l['head']), ('B', lambda l: l['prem']), ('HB', lambda l: l['head'] | l['prem'])):
        groups = collections.defaultdict(list)
        for n, l in LAW.items(): groups[kinds(f(l), g)].append(n)
        sizes = sorted((len(v) for v in groups.values()), reverse=True)
        per = {}
        for dom in sorted({l['domain'] for l in LAW.values()}):
            per[dom] = {'laws': sum(1 for l in LAW.values() if l['domain'] == dom), 'classes': len({k for k, ns in groups.items() for n in ns if LAW[n]['domain'] == dom})}
        out['forms'][gn + '_' + fn] = {'classes': len(groups), 'kinds': len({k for ks in groups for k in ks}), 'sizes': sizes[:8], 'singletons': sum(1 for s in sizes if s == 1), 'per_domain': per}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results/affects3.json'), 'w'), ensure_ascii=False, indent=1)
for k, v in out['forms'].items(): print(k, json.dumps({x: v[x] for x in ('classes', 'kinds', 'sizes', 'singletons', 'per_domain')}, ensure_ascii=False))
