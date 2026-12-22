"""Independent NumPy replay. Inputs are identical to patterns.cpp."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
import numpy as np
if not __debug__:
    raise RuntimeError("Enable assertions")


def records(path):
    return [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()]


def choices(g):
    edges = [(a,b) for a,b in combinations(range(len(g)),2) if g[a] >> b & 1]
    full = (1 << (1 << len(edges))) - 1
    zero = [full // (1 + (1 << (1 << i))) for i in range(len(edges))]
    bad = full
    for m in range(1<<(len(g)-1)):
        valid = full
        for i,(a,b) in enumerate(edges):
            if (m >> a & 1) == (m >> b & 1):
                valid &= zero[i] if m >> a & 1 else ~zero[i]
        # The other assignments use the opposite spokes.
        opp = full
        for i,(a,b) in enumerate(edges):
            if (m >> a & 1) == (m >> b & 1):
                opp &= ~zero[i] if m >> a & 1 else zero[i]
        bad &= ~(valid | opp)
    found = []
    for k in range(len(g)+1):
        for X in combinations(range(len(g)), k):
            group = frozenset(X)
            if any(pre <= group for pre in found):
                continue
            induced = [i for i,(a,b) in enumerate(edges) if a in group and b in group]
            ok = bad
            for i in induced:
                ok &= zero[i]
            if not ok:
                found.append(group)
                yield sum(1 << x for x in X), 27 if len(induced) <= 3 or k <= 4 else 21


G = records('links19.txt')
assert len(G)==934
keep={(i,m) for i,t,m in records("kept40.txt")}
marks={(i,m) for i,n,t,h,m in records("marks23.txt")}
deny=[set()for _ in G]
three=[set()for _ in G]
for i,n,t,h,m in records("removed"):
    deny[i].add(m*1024)
for name in ["removed.pairs","removed.two","removed42.txt","removed44.txt"]:
    for i,n,t,h,m,f in records(name):
        if name=="removed44.txt" and h==3:
            three[i].add(m)
        else:
            deny[i].add(1024*m+f)
bits=np.arange(1024)
pop=np.array(list(map(int.bit_count,range(1024))))
def patterns(n):
    for m in range(1<<n):
        h=m.bit_count()
        for f in range(m,-1,-1):
            if f & ~m:continue
            k=f.bit_count()
            if h+k>21-n:continue
            if n==10 and (h<3 or k>4 or (h+k==11 and k!=1) or (h+k==10 and k>2)):continue
            if n==8 and h<4 and k<2:continue
            yield m,f

arrays={n:np.array(list(patterns(n))).T for n in (8,9,10)}
expected=records(sys.argv[1])
cnt=0
for index,(n,*g) in enumerate(G):
    p=[q.bit_count()for q in g]
    t=sum(p)//2
    if t>16 or t<(11 if n==10 else 10):continue
    M,F=arrays[n]
    J,K=pop[M]-pop[F],pop[F]
    S=J+2*K
    five=sum(1<<i for i,v in enumerate(p) if v==5)
    good=M&five==five
    if n<10:
        good &= np.array([(index,j) in marks for j in range(1024)])[M]
    if n==8:
        four=sum(1<<i for i,v in enumerate(p) if v==4)
        strong={255}
        if index in (3,4):
            strong.update(255^(1<<i) for i,v in enumerate(p) if v==2)
        good &= (M&four==four) & ((K>0)|np.isin(M,list(strong)))
    if n==9:
        good &= (F&five==five) & (t-S<=10) & ((K>0)|((J>=3)&((J!=3)|(t<=12))))
    if n==10:
        weak=np.zeros_like(bits)+sum((((bits>>i)&1)==0)&((q&~bits)!=0) for i,q in enumerate(g) if p[i]==2)
        good &= (2*t+weak[M]<=28+S)&((t-S<11)|((t-S==11)&(J+K>=4)))
        if t>=14:
            good &= np.array([(index,j)in keep for j in range(1024)])[M]|(J+K>6)
    good &= ~np.isin(M,list(three[index])) & ~np.isin(1024*M+F,list(deny[index]))
    m,f,s=M[good],F[good],S[good]
    threshold=np.full(len(m),105)
    d=np.maximum(1,2*t-24-s) if n==10 else np.ones_like(s)
    base=np.array([sum(7-p[i] for i in range(n) if mask>>i&1)for mask in range(1<<n)])
    inside=np.array([sum((g[i]&mask).bit_count()for i in range(n) if mask>>i&1)//2 for mask in range(1<<n)])
    for x,_ in choices(g):
        if not np.any(threshold<=108): break
        active=(m&~x)&(~five|f)
        while True:
            new=active.copy()
            for i,q in enumerate(g):
                if not x>>i&1:
                    delete=pop[active&q]+((f>>i)&1)<(q&~x).bit_count()
                    new &= ~(delete.astype(int)<<i)
            if np.array_equal(active,new):break
            active=new
        group=active|x
        z=((1<<n)-1)^group
        if x.bit_count()==3:
            misses=4-pop[z]
            paid=base[z]+pop[m&z]+pop[f&z]
            budget=np.zeros_like(s)
            for r in range(1,5):
                room=r*pop[z]-np.maximum(0,r*d-2*(r*r//3))
                budget=np.maximum(budget,np.where(misses>=r,room,0))
            need=(192+n-8+s+paid-budget+1)//2
            threshold=np.maximum(threshold,np.where(misses<0,109,need))
        simple=(pop[group]<=4)|(inside[group]<=3)
        cost=base[group]+pop[m&group]+pop[f&group]
        bound=np.full(len(m),109)
        for w in range(10,24-n):
            r=23-n-w
            lost=np.maximum((r*d+1)//2,r*d-r*(r-1)//2)
            cut=np.maximum(0,r*d-2*(r*r//3))
            extra=np.where((w==10)|((w==11)&simple),12,0)
            internal=(8*w+extra-cost+1)//2
            if w==10:internal=np.maximum(31,internal)
            minimum=internal+lost+8*n-t+s
            other=(7*n+s-2*t-cost+192+n-8+s+extra-r*pop[z]+cut+1)//2
            minimum=np.maximum(minimum,other)
            if w==11:
                minimum=np.where(cost>np.where(simple,27,21),minimum,109)
            if w==10:
                minimum=np.where(cost>=30,minimum,109)
            bound=np.minimum(bound,minimum)
        threshold=np.maximum(threshold,bound)
    for a,b,low in zip(m,f,threshold):
        if low<=108:
            row=(index,n,t,a,b,low)
            assert expected[cnt]==row,(cnt,expected[cnt],row)
            cnt+=1
assert cnt==len(expected)
print("Independent labelling check",cnt)
