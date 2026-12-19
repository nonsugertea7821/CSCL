import sys; sys.path.insert(0,'.')
from world import *
ROOT=sys.argv[1]
T,orig,src=load_checker(ROOT)
TT,O,Dm=T.build(); V=T.variables(O)|{"rel_r"}
w=World(T,T.law_rules(O),list(TT.syntax_facts()),V)
lv=w.levels(); ar=w.arities()
print(len(w.rules),len(w.facts),len(ar), collections.Counter(lv[r] for r in ar))
F,nr,ne,bad,sec=w.run(); print(nr,ne,len(bad),sec)
print(sorted(V))
