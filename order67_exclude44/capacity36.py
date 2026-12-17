"""Upper bound on the number of positively charged rows in each profile."""
from proof import *
from link9 import links,combinations
from csv import reader
from collections import defaultdict
data=[tuple(map(int,r[1:])) for r in reader(open('domain37.csv')) if r[0]=='heavy10' and r[-1]=='36']
assert len(data)==336
assert max(40+r[7]-2*r[8] for r in data)==10
need={(r[5],r[6],r[8]) for r in data}
forced={int(r[0]):set(map(int,r[2:])) for r in map(str.split,open('tenEnds.txt')) if len(r)>1}
best=defaultdict(lambda:-1)
for idx,a in enumerate(links(10)):
    t=sum(map(len,a))//2
    if t<16 or max(map(len,a))>5:continue
    for j,k,z in need:
        if t!=z or len(forced[idx])>j+k:continue
        for extra in combinations(set(range(10))-forced[idx],j+k-len(forced[idx])):
            H=forced[idx]|set(extra)
            for K in combinations(H,k):
                w=[int(i in H)+int(i in K) for i in range(10)]
                sizes=[7+w[i]-len(a[i]) for i in range(10)]
                if min(sizes)<3 or max(sizes)>7:continue
                if any(2+sum(w[v] for v in a[i])>j+2*k for i in K):continue
                best[j,k,t]=max(best[j,k,t],sum(m>3 for m in sizes))
for D,a,b,f,B,j,k,s,t,e in data:
    print(a-10+j+k,b-j,f-1-k,t,40+s-2*t,best[j,k,t])
