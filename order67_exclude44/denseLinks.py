from proof import *
from link9 import links, L, combinations
from itertools import permutations,product
assert sys.argv[1:] in ([],["38"],["37"],["36"],["35"],["30"],["36","6"],["36","8"])
threshold=int(sys.argv[1]) if sys.argv[1:] else 39
def canonical(a):
    # Degree classes suffice for an invariant canonical representative.
    groups=[[i for i,h in enumerate(a) if len(h)==d] for d in sorted(set(map(len,a)))]
    best=None
    for parts in product(*(permutations(g) for g in groups)):
        p=sum(parts,())
        z=tuple(sum(1<<i for i,v in enumerate(p) if v in a[u]) for u in p)
        if best is None or z<best:best=z
    return best
seen=set(); visited=set()
for a in L+list(links(10)):
    if max(map(len,a))>5:continue
    for d in ((5,) if threshold==30 else (6,8,7) if threshold==36 else (7,) if threshold<=38 else (7,8)):
        if len(sys.argv)>2 and d!=int(sys.argv[2]):continue
        for C in combinations(range(len(a)),len(a)-d):
            if not any(a[i]&set(C) for i in C):continue
            h=sorted(set(range(len(a)))-set(C))
            b=[{j for j,v in enumerate(h) if v in a[u]} for u in h]
            if min(map(len,b))<d-7:continue
            if sum(map(len,b))<2*(threshold-d-(11-d)*d):continue
            raw=tuple(sum(1<<j for j in g) for g in b)
            if raw in visited:continue
            visited.add(raw)
            key=canonical(b)
            if key in seen:continue
            seen.add(key)
            print(d,*key)
