#!/usr/bin/env python3
"""事前登録 README の手順 1〜4。使い方: python3 -I run.py <リポジトリのルート>"""
import sys, glob, json, os, statistics, itertools, collections
import yaml
root = sys.argv[1] if len(sys.argv) > 1 else '.'
LAW = {}        # 法則名 -> {'domain','prem','head'}
EXCL = set()
def rels(x, out):
    if isinstance(x, dict):
        v = x.get('is')
        if isinstance(v, str):
            out.add(v)
        for k, y in x.items():
            if k == 'is': continue
            rels(y, out)
    elif isinstance(x, list):
        for y in x: rels(y, out)
files = sorted(glob.glob(os.path.join(root, 'cscl/library/*/*.yaml')))
laws_by_file = {}
for f in files:
    d = yaml.safe_load(open(f))
    dom = d['domain'] if isinstance(d['domain'], str) else d['domain'].get('name')
    for n, v in (d.get('individuals') or {}).items():
        if isinstance(v, dict) and v.get('is') == 'law_rule':
            LAW[n] = {'domain': dom, 'prem': set(), 'head': set()}
for f in files:
    d = yaml.safe_load(open(f))
    for fa in (d.get('facts') or []):
        if not isinstance(fa, dict): continue
        p = fa.get('is')
        if p in ('v_assume', 'v_derive', 'v_require') and fa.get('from') in LAW:
            s = set(); rels(fa.get('to'), s)
            LAW[fa['from']]['prem' if p == 'v_assume' else 'head'] |= s
# 関係名でない名前（位置・変数）を除く
NOT = {'from', 'to', 'new', 'neg'}
allnames = set()
for l in LAW.values():
    allnames |= l['prem'] | l['head']
def isvar(n): return n.startswith('var') or n in NOT
excluded = sorted(n for n in allnames if isvar(n))
for l in LAW.values():
    l['prem'] = {n for n in l['prem'] if not isvar(n)}
    l['head'] = {n for n in l['head'] if not isvar(n)}
forms = {'H': lambda l: frozenset(l['head']), 'B': lambda l: frozenset(l['prem']), 'HB': lambda l: frozenset(l['head'] | l['prem'])}
out = {'laws': len(LAW), 'domains': dict(collections.Counter(l['domain'] for l in LAW.values())),
       'relation_names': len({n for l in LAW.values() for n in l['prem'] | l['head']}), 'excluded_names': excluded, 'forms': {}}
cls = {}
for fn, f in forms.items():
    groups = collections.defaultdict(list)
    for n, l in LAW.items(): groups[f(l)].append(n)
    cls[fn] = {n: k for k, ns in groups.items() for n in ns}
    sizes = sorted((len(v) for v in groups.values()), reverse=True)
    per_dom = {}
    for dom in out['domains']:
        ks = {cls[fn][n] for n, l in LAW.items() if l['domain'] == dom}
        per_dom[dom] = {'laws': out['domains'][dom], 'classes': len(ks)}
    empty = len(groups.get(frozenset(), []))
    out['forms'][fn] = {'classes': len(groups), 'max': sizes[0], 'median': statistics.median(sizes), 'singletons': sum(1 for s in sizes if s == 1),
                        'empty_class_laws': empty, 'per_domain': per_dom}
# 領域をまたぐ類
for fn in forms:
    cross = 0
    byc = collections.defaultdict(set)
    for n, l in LAW.items(): byc[cls[fn][n]].add(l['domain'])
    out['forms'][fn]['classes_spanning_domains'] = sum(1 for s in byc.values() if len(s) > 1)
# 細分の関係: A が B の細分 ⇔ A の同じ類なら B の同じ類
def refines(a, b):
    return all(cls[b][x] == cls[b][y] for x, y in itertools.combinations(LAW, 2) if cls[a][x] == cls[a][y])
out['refines'] = {f'{a}->{b}': refines(a, b) for a in forms for b in forms if a != b}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results/affects.json'), 'w'), ensure_ascii=False, indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'forms'}, ensure_ascii=False))
for fn, v in out['forms'].items(): print(fn, json.dumps(v, ensure_ascii=False))
