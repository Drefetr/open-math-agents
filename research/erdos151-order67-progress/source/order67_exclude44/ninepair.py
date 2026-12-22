from ninefilter import *
from leaves import cost
from functools import lru_cache
rowsigs={sub(a,set(range(len(a)))-h-{i}-set(k)) for a in L if max(map(len,a))<=4 for i,h in enumerate(a) for r in range(3) for k in combinations(set(range(len(a)))-h-{i},r)}
def pairs(a,cuts):
    M=[m for m in masks(a) if 4<=m.bit_count()<=6 and sub(a,{i for i in range(11) if m>>i&1}) in rowsigs]
    for i,h in enumerate(a):
        if cost(M,cuts,i)+len(h)>9:return False
        for j in h:
            if j>=i:continue
            cs=[c for c in cuts if all(f>>j&1 for f in c)]
            if cost(M,cs,i)+len(a[j]&h)>4:return False
    return True
