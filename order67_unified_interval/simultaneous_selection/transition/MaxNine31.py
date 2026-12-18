"""Replay the local exclusion of degrees ten and eleven for slack <= 512."""
from collections import Counter
from itertools import combinations
from No14 import P

def links11(deg):
    g=[set() for _ in deg]
    def rec(i):
        if i==11:
            yield [row.copy() for row in g]
            return
        choices=[j for j in range(i+1,11) if len(g[j])<deg[j] and not g[i]&g[j]]
        for chosen in combinations(choices,deg[i]-len(g[i])):
            if any(j>i+1 and j-1 not in chosen and deg[j-1]==deg[j]
                   and g[j-1]==g[j] for j in chosen):
                continue
            if any(deg[j]-len(g[j])-(j in chosen)>10-i-1 for j in range(i+1,11)):
                continue
            for j in chosen:
                g[i].add(j)
                g[j].add(i)
            yield from rec(i+1)
            for j in chosen:
                g[i].remove(j)
                g[j].remove(i)
    yield from rec(0)


def isomorphic(g,h):
    def rec(p):
        i=len(p)
        if i==len(g):
            return True
        return any(j not in p and len(g[i])==len(h[j])
                   and all((x in g[i])==(y in h[j]) for x,y in enumerate(p))
                   and rec(p+[j]) for j in range(len(g)))
    return rec([])


def candidates10(g):
    t=sum(map(len,g))//2
    for h in range(11):
        if 104*t+276*(10-h)<3848-512:
            continue
        for marked in combinations(range(10),h):
            m=set(marked)
            if any(len(N)>4 and i not in m for i,N in enumerate(g)):
                continue
            price=sum(P.PRICE[len(N)][len(m&N)] for i,N in enumerate(g) if i not in m)
            if 173<=3848-104*t-price<=512:
                yield m


def verify(g,bad,counts):
    d=len(g)
    counts[d,'start']+=len(bad)
    for x,N in enumerate(g):
        for y in N:
            if y>x and any(not {x,y}&m for m in bad) and P.impossible(g,x,y):
                bad=[m for m in bad if {x,y}&m]
    if not bad:
        return
    counts[d,'triangle']+=len(bad)
    if d==10 and sum(map(len,g))==40:
        pairs={frozenset(N) for N in g}
        assert len(pairs)==5 and all(sum(N==p for N in g)==2 for p in pairs)
        assert all(len(N)==4 for N in g)
        for m in bad:
            assert any(x not in m and any(len({y for y in N-m if g[y]==p})==2
                       for p in pairs) for x,N in enumerate(g))
        i,j=next((a,b) for a,b in combinations(g[0],2) if g[a]==g[b])
        bad=[set(range(10))-{0,i,j}]
    edges,base=P.blocked(g)
    for m in bad:
        D=set(base)
        while D:
            old=len(D)
            for x,y in edges:
                if x in m or y in m:
                    continue
                P.sieve(D,*P.pair_blocks(g,edges,D,x,y))
                if not D:
                    break
            assert old>len(D)


def main():
    P.L=P.links()
    assert all(len(g)==8 for g in P.L[:7])
    counts=Counter()
    reps=[]
    for deg in [(4,)*11, (3,3)+(4,)*9]:
        for g in links11(deg):
            counts['labellings']+=1
            if any(isomorphic(g,h) for h in reps):
                continue
            reps.append(g)
            if any(sum((w>>x&1)==(w>>y&1) for x,N in enumerate(g) for y in N if y>x)<2
                   for w in range(1024)):
                continue
            verify(g,[set()],counts)
    print('Eleven-link cases',len(reps),dict(counts))
    for g in P.L:
        if len(g)==10:
            verify(g,list(candidates10(g)),counts)
    print(dict(counts))
    print('Every vertex has degree eight or nine at order 31 and excess 16')


if __name__=='__main__':
    main()
