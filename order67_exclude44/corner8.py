"""Two adjacent common neighbours of a ten v and a nonadjacent ten or nine x. Build link tables."""
from proof import *
from link9 import L,links
from denseRoot import code
nine=sys.argv[1:]==["nine"]
extended=sys.argv[1:]==["eight35"]
ten=[a for a in links(10) if max(map(len,a))<=5]
top=[a for a in ten if sum(map(len,a))==40]
assert len(top)==2
from endpoint44 import allroot,families,obstruction
F=allroot(L[:7],4)
pairs=set()
for a in (ten if nine or extended else top):
    if not extended and sum(map(len,a))<32:continue
    heavy={i for i,h in enumerate(a) if len(h)==5 or (not nine and len(h)==4 and not obstruction(4,set(families(a,i,4)),F))}
    for i,h in enumerate(a):
        for j in h:
            for p in range(int(i in heavy),3):
                for q in range(int(j in heavy),3 if nine or extended else 3-p):
                    pairs.add((len(h),p,len(a[j]),q))
for r in sorted(pairs): print(0,*r)
# At an owner the two distinguished positions have exactly one common neighbour.
out=set()
for a in L+ten:
    if max(map(len,a))>5:continue
    for v,h in enumerate(a):
        if len(h)<(2 if nine or extended else 3):continue
        M=set(range(len(a)))-h-{v}
        for x in M:
            if len(h&a[x])!=1:continue
            w=next(iter(h&a[x]))
            m=len(a[w])-2
            if m<0:continue
            u,z=code(a,M,x)
            out.add((len(a)-8,len(h),m,len(M),u,*z))
for r in sorted(out):print(1,*r)
# At x record the internal positions with the two labelled contact masks.
def mask(h,b):
    return sum(1<<j for j,v in enumerate(b) if v in h)
out=set()
for a in (L[7:] if nine else ten):
    if max(map(len,a))>5:continue
    for i,h in enumerate(a):
        for j in h:
            if j<i:continue
            b=sorted(set(range(len(a)))-{i,j})
            out.add(tuple(mask(a[v],b) for v in b+[i,j]))
for r in sorted(out):print(2,*r)
