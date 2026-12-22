"""Supplementary integer replay to Peeling.md. Run python3 -B tight.py"""
from itertools import combinations
from collections import Counter
from mixed_rank import links

def verify():
    counts=Counter()
    for h in (5,6,7):
        for L in links(h):
            if min(map(len,L))<2: continue
            V=set(range(h))
            F={frozenset((i,j)) for i,j in combinations(V,2) if j in L[i]}
            required=set()
            for bits in range(1<<h):
                unsplit=[edge for edge in F if len({bits>>i&1 for i in edge})==1]
                if len(unsplit)==1: required.update(unsplit[0])
            for E in combinations(V,10-h):
                E=set(E)
                if not required<=E:continue
                W=V-E
                if any(len(L[i])==4 and L[i]&W for i in W):continue
                ix=sorted((len(L[i]&E),len(L[i]&W))for i in W)
                ex=sorted((len(L[i]&E),len(L[i]&W))for i in E)
                if h==5:
                    assert not W
                    counts['point']+=1
                elif h==6:
                    assert ix==[(2,0)]*2
                    assert ex==[(1,2)]*2+[(2,0)]*2
                    counts['path']+=1
                elif not any(b for a,b in ix):
                    assert ix==[(2,0)]*4
                    assert ex==[(0,4)]+[(1,2)]*2
                    counts['isolated']+=1
                else:
                    assert all(a==1 and b in (1,2) for a,b in ix)
                    assert ex==[(1,2)]*2+[(2,0)]
                    counts['triangle']+=1
    print(counts)
if __name__=='__main__':verify()
