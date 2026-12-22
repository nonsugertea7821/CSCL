"""名前空間の案への収まりを数える（README の手順 1〜4）。使い方: python3 measure.py > results/raw.txt"""
import glob, yaml, collections, itertools
ASSIGN = {'syntax':'writer','ontology':'writer','std':'writer','signature':'writer','ja_basic':'writer','en_basic':'writer',
          'interp':'interpreter','ja_dict':'interpreter',
          'runtime':'executor','exec':'executor','exec_world':'executor','heartbeat':'executor'}
LAW = {'law_rule','law_given','law_relation'}
dom = {}
for f in sorted(glob.glob('cscl/library/*/*.yaml')):
    d = yaml.safe_load(open(f, encoding='utf-8'))
    n = d['domain']
    nodes = d.get('nodes') or {}
    inds = d.get('individuals') or {}
    facts = d.get('facts') or []
    laws = sum(1 for v in inds.values() if isinstance(v, dict) and str(v.get('is','')).split('.')[-1] in LAW)
    use = sorted({x['to'] for x in facts if isinstance(x, dict) and str(x.get('is','')).endswith('v_use') and x.get('from') == n})
    dom[n] = dict(nodes=len(nodes), inds=len(inds), facts=len(facts), laws=laws, use=use)
print('領域  ノード 個体 事実 うち法則(個体) 割り当て')
for n, v in dom.items():
    print(f"{n:11s} {v['nodes']:5d} {v['inds']:5d} {v['facts']:5d} {v['laws']:5d}  {ASSIGN.get(n,'-')}")
tot = lambda k, names: sum(dom[n][k] for n in names)
ns = collections.defaultdict(list)
for n in dom: ns[ASSIGN.get(n, '(割り当て先なし)')].append(n)
print('\n名前空間ごとの要素（ノード+個体+事実）')
all_el = sum(v['nodes']+v['inds']+v['facts'] for v in dom.values())
for k, names in ns.items():
    e = sum(dom[n]['nodes']+dom[n]['inds']+dom[n]['facts'] for n in names)
    print(f"{k:14s} 領域 {len(names)} 要素 {e} ({100*e/all_el:.1f}%) {names}")
print('全体', all_el)
print('\n法則の個体: 全体', sum(v['laws'] for v in dom.values()), ' 領域別', {n: v['laws'] for n, v in dom.items() if v['laws']})
edges = collections.Counter()
for n, v in dom.items():
    for u in v['use']:
        if u in dom: edges[(ASSIGN.get(n,'(なし)'), ASSIGN.get(u,'(なし)'))] += 1
print('\n名前空間の間の v_use の辺（from → to: 数）')
for (a, b), c in sorted(edges.items()): print(f"  {a} → {b}: {c}")
# 循環（自己ループを除く）
g = collections.defaultdict(set)
for (a, b) in edges:
    if a != b: g[a].add(b)
def cyc():
    seen, st = set(), set()
    def dfs(x, path):
        if x in st: return path[path.index(x):]+[x]
        if x in seen: return None
        seen.add(x); st.add(x)
        for y in g[x]:
            r = dfs(y, path+[x])
            if r: return r
        st.discard(x); return None
    for x in list(g):
        r = dfs(x, [])
        if r: return r
print('循環:', cyc())
print('\n領域間の v_use（領域 → 使う領域）')
for n, v in dom.items(): print(f"  {n} → {v['use']}")
