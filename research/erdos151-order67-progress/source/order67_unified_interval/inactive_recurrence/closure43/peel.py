from itertools import combinations
from mixed_rank import links

def verify():
    for h in (5,6,7):
        count=exception=0
        for L in links(h):
            if min(map(len,L))<2: continue
            count+=1
            V=set(range(h))
            required=set()
            F={frozenset((i,j)) for i,j in combinations(V,2) if j in L[i]}
            for bits in range(1<<h):
                unsplit=[edge for edge in F if len({bits>>i&1 for i in edge})==1]
                if len(unsplit)==1: required.update(unsplit[0])
            if len(required)>=10-h: continue
            exception+=1
            assert h==7 and len(required)==2 and frozenset(required) in F
            p,= [i for i in V if len(L[i])==4]
            assert L[p]==V-{p}-required
        print(h,count,exception)
if __name__=='__main__':verify()
