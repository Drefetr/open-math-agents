from proof import *
from link9 import L,links,combinations
def sigrow(a,h):
    return tuple(sorted(sum(1<<(4*len(a[j]&h)) for j in a[i]&h) for i in h))
t={}
for a in L+list(links(10)):
    if max(map(len,a))>5:continue
    for d in range(3,len(a)-1):
        for h in combinations(range(len(a)),d):
            c=set(range(len(a)))-set(h)
            if any(a[i]&c for i in c):
                z=sigrow(a,set(h))
                t[z]=t.get(z,0)|1<<(len(a)-8)
for z,m in sorted(t.items()):print(len(z),*z,m)
