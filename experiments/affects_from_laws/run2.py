#!/usr/bin/env python3
"""追加 1。使い方: python3 -I run2.py <リポジトリのルート>"""
import sys, glob, json, os, statistics, collections, itertools
import yaml
root = sys.argv[1] if len(sys.argv) > 1 else '.'
files = sorted(glob.glob(os.path.join(root, 'cscl/library/*/*.yaml')))
decl = collections.defaultdict(set)   # 名前 -> 宣言元の領域
LAW = {}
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
    elif isinstance(b, list):
        for n in b: decl[n if isinstance(n, str) else list(n)[0]].add(dom)
    for n, v in (d.get('individuals') or {}).items():
        if isinstance(v, dict) and v.get('is') == 'law_rule':
            LAW[n] = {'domain': dom, 'prem': set(), 'head': set()}
for f in files:
    d = yaml.safe_load(open(f))
    for fa in (d.get('facts') or []):
        if isinstance(fa, dict) and fa.get('is') in ('v_assume', 'v_derive', 'v_require') and fa.get('from') in LAW:
            s = set(); rels(fa.get('to'), s)
            LAW[fa['from']]['prem' if fa['is'] == 'v_assume' else 'head'] |= s
NOT = {'from', 'to', 'new', 'neg'}
def doms(names):
    out = set()
    for n in names:
        if n in NOT or n.startswith('var'): continue
        # 修飾名（ドメイン.名前）は後ろを使う
        m = n.split('.')[-1]
        out |= decl.get(m, set()) or {'?' }
    return frozenset(out)
multi = sorted(n for n, s in decl.items() if len(s) > 1)
undeclared = sorted({n.split('.')[-1] for l in LAW.values() for n in l['prem'] | l['head'] if n not in NOT and not n.startswith('var') and not decl.get(n.split('.')[-1])})
forms = {'H': lambda l: doms(l['head']), 'B': lambda l: doms(l['prem']), 'HB': lambda l: doms(l['head'] | l['prem'])}
out = {'laws': len(LAW), 'multi_declared': multi, 'undeclared_names': undeclared, 'forms': {}}
for fn, f in forms.items():
    groups = collections.defaultdict(list)
    for n, l in LAW.items(): groups[f(l)].append(n)
    sizes = sorted((len(v) for v in groups.values()), reverse=True)
    per_dom = {}
    for dom in sorted({l['domain'] for l in LAW.values()}):
        ks = {k for k, ns in groups.items() for n in ns if LAW[n]['domain'] == dom}
        per_dom[dom] = {'laws': sum(1 for l in LAW.values() if l['domain'] == dom), 'classes': len(ks)}
    out['forms'][fn] = {'classes': len(groups), 'sizes': sizes[:12], 'classes_detail': {','.join(sorted(k)): len(v) for k, v in groups.items()}, 'per_domain': per_dom}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results/affects2.json'), 'w'), ensure_ascii=False, indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'forms'}, ensure_ascii=False))
for fn, v in out['forms'].items(): print(fn, json.dumps({k: v[k] for k in ('classes', 'sizes', 'per_domain')}, ensure_ascii=False))
