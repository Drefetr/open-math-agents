"""Three common neighbours of two tens with dense links."""
from endpoint44 import L, links, allroot, families, obstruction
from proof import graph
from itertools import combinations, permutations
from collections import Counter
import sys

def sig(a,X):
    return tuple(sorted(tuple(sorted(len(a[j]&X) for j in a[i]&X)) for i in X))

F=allroot(L[:7],4)
def fits(a,x):
    d=len(a[x])
    return d<=3 or d==4 and obstruction(4,set(families(a,x,4)),F)

pairs={(len(h),len(g),len(h&g)) for a in L[:7] for i,h in enumerate(a)
       for j,g in enumerate(a) if j!=i and j not in h}
ten=[a for a in links(10) if max(map(len,a))<=5 and sum(map(len,a))>=38]
assert len(ten)==10
configs=set()
for a in ten:
    light={x for x in range(10) if fits(a,x)}
    for i,j,k in permutations(light,3):
        if i not in a[j] or k in a[i]:continue
        d=1+int(k in a[j])
        configs.add((sum(map(len,a))//2,d,tuple(len(a[v]) for v in (i,j,k)),
                     sig(a,set(range(10))-{i,j,k})))
patterns=set()
for t,d,u,h in configs:
    for r,e,v,b in configs:
        if e!=d:continue
        if all((p,q,c) in pairs for p,q,c in zip(u,v,(1,d,d-1))):
            patterns.add((t,r,d,u,v,h,b))
assert len(patterns)==1
t,r,d,u,v,h,b=next(iter(patterns))
assert t==r==19 and d==2 and u==v==(3,4,3) and h==b
print('unique pattern',t,r,d,u,v,h,file=sys.stderr)
count=Counter()
kept=Counter()
def removable(masks):
    for h in masks:
        d=[(j&h).bit_count() for i,j in enumerate(masks) if h>>i&1]
        if not d or max(d)==0 or max(d)==len(d)-1 and sum(d)==2*max(d):
            return True
    return False
for line in open('../order67_exclude45/residual11_exc.txt'):
    z=int(line.split()[1])
    e=z.bit_count()+7
    if e>37:continue
    a=graph(z)
    if max(map(len,a))>8:continue
    for B in combinations(range(11),7):
        if any(len(a[i])>7 for i in B) or sig(a,set(B))!=b:continue
        count[e]+=1
        masks=(*(sum(1<<j for j in a[i])+(2048 if i in B else 0) for i in range(11)),sum(1<<i for i in B))
        if removable(masks):continue
        print(e,13,*masks)
        kept[e]+=1
assert count=={35:4,36:20,37:27}
assert kept=={35:4,36:18,37:20}
print('after removals',kept,file=sys.stderr)
print('residuals',count,file=sys.stderr)
