from link9 import L,combinations
from itertools import product, permutations
from collections import Counter
import sys
def canonical(a):
    groups=[[i for i,h in enumerate(a) if len(h)==d] for d in sorted(set(map(len,a)))]
    best=None
    for parts in product(*(permutations(g) for g in groups)):
        p=sum(parts,())
        z=tuple(sum(1<<i for i,v in enumerate(p) if v in a[u]) for u in p)
        if best is None or z<best:best=z
    return best
def roots():
    seen=set()
    for a in L:
        if max(map(len,a))>4:continue
        for d in (5,6):
            if d+2>len(a):continue
            for C in combinations(range(len(a)),len(a)-d):
                if not any(a[i]&set(C) for i in C):continue
                h=sorted(set(range(len(a)))-set(C))
                b=[{j for j,v in enumerate(h) if v in a[u]} for u in h]
                key=canonical(b)
                if key not in seen:
                    seen.add(key);yield d,key
if __name__=='__main__':
    z=Counter()
    for d,b in roots():
        print(d,*b)
        z[d,sum(v.bit_count() for v in b)//2]+=1
    print(sorted(z.items()),file=sys.stderr)
