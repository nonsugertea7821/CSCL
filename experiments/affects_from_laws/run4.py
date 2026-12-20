#!/usr/bin/env python3
"""追加 3。使い方: python3 -I run4.py <リポジトリのルート>"""
import sys, glob, json, os, collections
import yaml
root = sys.argv[1] if len(sys.argv) > 1 else '.'
files = sorted(glob.glob(os.path.join(root, 'cscl/library/*/*.yaml')))
decl = collections.defaultdict(set); LAW = {}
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
    for sec in ('nodes', 'individuals'):
        for n in (d.get(sec) or {}): decl[n].add(dom)
    b = d.get('base')
    if isinstance(b, dict):
        for n in b: decl[n].add(dom)
    for n, v in (d.get('individuals') or {}).items():
        if isinstance(v, dict) and v.get('is') == 'law_rule': LAW[n] = {'domain': dom, 'prem': set(), 'head': set()}
for f in files:
    d = yaml.safe_load(open(f))
    for fa in (d.get('facts') or []):
        if isinstance(fa, dict) and fa.get('is') in ('v_assume', 'v_derive', 'v_require') and fa.get('from') in LAW:
            s = set(); rels(fa.get('to'), s)
            LAW[fa['from']]['prem' if fa['is'] == 'v_assume' else 'head'] |= s
NOT = {'from', 'to', 'new', 'neg'}
def ok(n): return n not in NOT and not n.startswith('var')
def stem(n):
    n = n.split('.')[-1]; t = [x for x in n.split('_') if x]
    if t and t[0] in ('r', 'v') and len(t) > 1: t = t[1:]
    return t[0] if t else n
headcount = collections.defaultdict(collections.Counter)
for l in LAW.values():
    for n in l['head']:
        if ok(n): headcount[n.split('.')[-1]][l['domain']] += 1
def home(n):
    n = n.split('.')[-1]
    if headcount[n]: return headcount[n].most_common(1)[0][0]
    return sorted(decl.get(n, {'?'}))[0]
out = {'laws': len(LAW), 'forms': {}}
for gn, g in (('stem', stem), ('home', home)):
    for fn, f in (('H', lambda l: l['head']), ('B', lambda l: l['prem']), ('HB', lambda l: l['head'] | l['prem'])):
        groups = collections.defaultdict(list)
        for n, l in LAW.items(): groups[frozenset(g(x) for x in f(l) if ok(x))].append(n)
        sizes = sorted((len(v) for v in groups.values()), reverse=True)
        per = {dom: {'laws': sum(1 for l in LAW.values() if l['domain'] == dom),
                     'classes': len({k for k, ns in groups.items() for n in ns if LAW[n]['domain'] == dom})}
               for dom in sorted({l['domain'] for l in LAW.values()})}
        fams = {g(x) for l in LAW.values() for x in l['head'] | l['prem'] if ok(x)}
        out['forms'][gn + '_' + fn] = {'classes': len(groups), 'families': len(fams), 'sizes': sizes[:8], 'singletons': sum(1 for s in sizes if s == 1), 'per_domain': per}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results/affects4.json'), 'w'), ensure_ascii=False, indent=1)
for k, v in out['forms'].items(): print(k, json.dumps({x: v[x] for x in ('classes', 'families', 'sizes', 'singletons', 'per_domain')}, ensure_ascii=False))
