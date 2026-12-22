"""Exact local replay of orders 25 to 27 at excess 14. Uses the TenPrice enumeration."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parents[3] /
                      'order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30'))
import TenPrice as P

# (slack cap, maximum combined omissions after centre, constant, slope,
#  charge at 8, charge at 9, bonus by mixed label)
prices=[
    (2024,6,1648,2798,0,412,{(2,2):145,(3,3):219,(4,4):103}),
    (1264,7,221,320,7,59,{(2,1):11,(3,3):8})
]


def forcing_paths(edges, blocked):
    for i,j in combinations(range(len(edges)),2):
        X=set(edges[i])|set(edges[j])
        if len(X)==3 and all(w & ((1<<i)|(1<<j)) for w in blocked):
            yield X


def possible(g, m, f, paths, cap):
    # m marks neighbours of degree >= 9 and f marks those of degree >= 10.
    d=len(g)
    for X in paths:
        omit=set(range(d))-X-m
        while True:
            old=len(omit)
            for i in m-X-f:
                if len(g[i])>=5 or g[i]&omit:
                    omit.add(i)
            if len(omit)==old:
                break
        z=len(omit)
        if z>cap:
            return False
        paid=sum(7+(i in m)-len(g[i]) for i in omit)
        extra=max(r*z-max(0,r-2*(r*r//3)) for r in range(cap+1-z))
        if paid>14-(d-8)-len(m)-len(f)+extra:
            return False
    return True


def cases(g):
    d=len(g)
    t=sum(map(len,g))//2
    for h in range(d+1):
        if d==10 and 104*t+276*(d-h)<=3848-173:
            continue
        for marked in combinations(range(d),h):
            m=set(marked)
            if any(i not in m and (len(N)>4 or d==8 and
                   (len(N)>3 or len(N-m)>1)) for i,N in enumerate(g)):
                continue
            labels=[(len(N),len(N&m)) for i,N in enumerate(g) if (i in m)==(d==8)]
            cost=sum(P.PRICE[p][j] for p,j in labels)
            slack=488+1680*(d-8)-104*t+(cost if d==8 else -cost)
            if d==10:
                if 73<=slack<173:
                    yield m,False,[]
                continue
            if not 0<=slack<=2024:
                continue
            tests=[]
            for lim,cap,A,B,u,v,bonus in prices:
                if slack>lim:
                    continue
                adjust=sum(bonus.get(label,0)+u-v for label in labels)
                deficit=A-B*(d-8)+(adjust if d==8 else -adjust)-slack
                if deficit>0:
                    tests.append((cap,deficit,u if d==8 else v))
            k333=d==9 and h>=6 and slack<108
            if k333 or tests:
                yield m,k333,tests


def verify(g, opposite, counts):
    d=len(g)
    bad=list(cases(g))
    if not bad:
        return
    counts[d,'start']+=len(bad)
    for x,N in enumerate(g):
        for y in N:
            if y>x and any(not {x,y}&m for m,_,_ in bad) and P.impossible(g,x,y):
                bad=[item for item in bad if {x,y}&item[0]]
    if not bad:
        return
    counts[d,'triangle']+=len(bad)
    if d==10 and sum(map(len,g))==40:
        # Same light twin argument as in TenPrice.py.
        pairs={frozenset(N) for N in g}
        assert len(pairs)==5 and all(sum(N==p for N in g)==2 for p in pairs)
        assert all(len(N)==4 for N in g)
        for m,_,_ in bad:
            assert any(x not in m and any(len({y for y in N-m if g[y]==p})==2
                       for p in pairs) for x,N in enumerate(g))
        i,j=next((a,b) for a,b in combinations(g[0],2) if g[a]==g[b])
        bad=[(set(range(10))-{0,i,j},False,[])]
    edges,blocked=P.blocked(g)
    groups={}
    for m,k333,tests in bad:
        remaining=set(blocked)
        while remaining:
            old=len(remaining)
            for x,y in edges:
                if x in m or y in m:
                    continue
                if (x,y) not in groups:
                    groups[x,y]=P.pair_blocks(g,edges,blocked,x,y)
                P.sieve(remaining,*groups[x,y])
                if not remaining:
                    break
            if old==len(remaining):
                break
        if not remaining:
            continue
        assert d<10
        if any(i not in m and len(N)==4 and
               not P.obstruction(4,set(P.families(g,i,4)),opposite)
               for i,N in enumerate(g)):
            continue
        counts[d,'paths']+=1
        assert not k333
        paths=list(forcing_paths(edges,remaining))
        for cap,deficit,penalty in tests:
            counts[d,cap]+=1
            for k in range(len(m)+1):
                if penalty*k>=deficit:
                    break
                for f in combinations(m,k):
                    assert not possible(g,m,set(f),paths,cap),(d,g,m,k,f,deficit)


def main():
    P.L=P.links()
    assert all(len(g)==8 for g in P.L[:7])
    for g in P.L[:7]:
        assert all(any(set(C)&g[i] for i in C) for C in combinations(range(8),5))
    counts=Counter()
    opposite=P.allroot(P.L[:7],4)
    for g in P.L:
        verify(g,opposite,counts)
    print(dict(counts))
    for n in (25,26,27):
        lim,cap,A,B,u,v,bonus=prices[int(n>25)]
        for d in [10,11,12,13]:
            assert (173 if d==10 else 73)>=A-B*(d-8)+v*d
        assert n-1-(19 if n==27 else 18)==cap
        bound=14*1524-n*760-312
        assert bound<=lim and A*n-14*B>bound
        print(f'Order {n}, excess 14 excluded by {A*n-14*B} > {bound}')


if __name__=='__main__':
    main()
