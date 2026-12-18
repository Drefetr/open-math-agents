"""Exact corner replay for the small-order, excess-16 maximum-nine test."""
import json
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from No14 import P, forcing_paths

price={(a,(b,tuple(p)),(c,tuple(q))):v for
       a,(b,p),(c,q),v in json.loads(Path(__file__).with_suffix('.json').read_text())}


def passes(g,m,paths,cap):
    # m is the set of degree-nine positions. Repeat No14 with excess 16.
    d=len(g)
    for X in paths:
        Z=set(range(d))-X-m
        while True:
            old=len(Z)
            for i in m-X:
                if g[i]&Z:
                    Z.add(i)
            if old==len(Z):
                break
        z=len(Z)
        if z>cap:
            return False
        paid=sum(7+(i in m)-len(g[i]) for i in Z)
        extra=max(r*z-max(0,r-2*(r*r//3)) for r in range(cap+1-z))
        if paid>16-(d-8)-len(m)+extra:
            return False
    return True


def markings(g,opposite):
    if any(len(N)>4 for N in g):
        return
    n=len(g)
    t=sum(map(len,g))//2
    candidates=[]
    for w in range(1<<n):
        m=set(P.bits(w))
        if n==8 and any(i not in m and (len(N)>3 or len(N-m)>1)
                        for i,N in enumerate(g)):
            continue
        C=sum(P.PRICE[len(N)][len(N&m)] for i,N in enumerate(g) if (i in m)==(n==8))
        s=488+1680*(n-8)-104*t+(C if n==8 else -C)
        if s>=0:
            candidates.append((m,s))
    for x,Y in enumerate(g):
        for y in Y:
            if x<y and any(not m&{x,y} for m,s in candidates) and P.impossible(g,x,y):
                candidates=[(m,s) for m,s in candidates if m&{x,y}]
    if not candidates:
        return
    edges,blocked=P.blocked(g)
    groups={(x,y):P.pair_blocks(g,edges,blocked,x,y) for x,y in edges}
    for m,s in candidates:
        D=set(blocked)
        while D:
            old=len(D)
            for x,y in edges:
                if not m&{x,y}:
                    P.sieve(D,*groups[x,y])
            if old==len(D):
                break
        if D and not any(i not in m and len(N)==4 and
                         not P.obstruction(4,set(P.families(g,i,4)),opposite)
                         for i,N in enumerate(g)):
            yield m,s,list(forcing_paths(edges,D))


def main():
    P.L=P.links()
    assert [len(g) for g in P.L[:68]]==[8]*7+[9]*61
    opp5=P.allroot(P.L[7:68],5)
    assert not P.obstruction(5,opp5,opp5)
    opp=P.allroot(P.L[:7],4)
    roles=defaultdict(set)
    count=Counter()
    for g in P.L[:68]:
        a=len(g)-8
        for m,s,paths in markings(g,opp):
            if not passes(g,m,paths,8):
                continue
            count[8]+=1
            assert not a or s>=176
            if not passes(g,m,paths,7):
                continue
            count[7]+=1
            total=-497 if a else 1448
            for x,Y in enumerate(g):
                for y in Y:
                    if y<=x:
                        continue
                    b,c=int(x in m),int(y in m)
                    p,q=(len(Y),len(Y&m)),(len(g[y]),len(g[y]&m))
                    key=(a,*sorted(((b,p),(c,q))))
                    cost=price.get(key,0)
                    total+=cost
                    roles[a,b,c,p,q].add(cost)
                    roles[a,c,b,q,p].add(cost)
            assert total<=s
    tests=0
    for (a,b,c,p,q),U in roles.items():
        for z in ((d,j) for d in range(2,5) for j in range(d+1)):
            V=roles.get((b,a,c,p,z),())
            W=roles.get((c,b,a,z,q),())
            for u,v,w in product(U,V,W):
                tests+=1
                assert u+v+w>=0
    print(dict(count),tests,'matched corner tests')
    for n in range(25,29):
        lower=(n-16)*1448-16*497 if n<28 else 16*176
        upper=16*1524-760*n-312
        assert lower>upper
        print(n,lower,'>',upper)


if __name__=='__main__':
    main()
