"""Keep a distinguished common neighbour in the endpoint obstruction."""
from endpoint44 import families, permutations, obstruction, allroot, L, links
from collections import Counter
from csv import reader
from functools import lru_cache

@lru_cache(None)
def align(F,G,d,i,j):
    n = 1 << d
    for p in permutations(range(d)):
        if p[i] != j:
            continue
        relabel = [sum(1 << p[h] for h in range(d) if u >> h & 1) for u in range(n)]
        for f in F:
            U = [x for u,x in enumerate(relabel) if f >> u & 1]
            block = sum(1 << z for z in range(n) if all((x&z) and (x|z)!=n-1 for x in U))
            if any(g & block == g for g in G):
                return True
    return False

def possible(a,u,w,b,v,r):
    d = len(a[u])
    assert d == len(b[v])
    return align(tuple(families(a,u,d)), tuple(families(b,v,d)), d,
                 list(a[u]).index(w), list(b[v]).index(r))

def check():
    # Link at one common eight. The other common eight is r.
    configs = []
    for b in L[:7]:
        for v in range(8):
            for x in range(8):
                if v==x or x in b[v] or len(b[v]&b[x])!=1:
                    continue
                assert len(b[v])+len(b[x])<=6
                configs.append((b,v,x,next(iter(b[v]&b[x]))))
    print('Eight-link ordered pairs',len(configs))
    F = allroot(L[:7],4)
    minima = Counter()
    aligned = 0
    max22 = 0
    for h,a in enumerate(links(10)):
        t = sum(map(len,a))//2
        if max(map(len,a))>5:
            continue
        if any(len(a[i])==len(a[j])==2 for i in range(10) for j in a[i]):
            max22=max(max22,t)
        if t<19:
            continue
        light = {i for i,N in enumerate(a) if len(N)<4 or
                 (len(N)==4 and obstruction(4,set(families(a,i,4)),F))}
        for u in light:
            for w in a[u]&light:
                d = len(a[u])+len(a[w])
                minima[t,d] += 1
                assert d>=6
                if t==20:
                    assert len(a[u])==len(a[w])==4
                if d==6:
                    assert len(a[u])==len(a[w])==3
                    for b,v,x,r in configs:
                        if len(b[v])==len(b[x])==3:
                            aligned += 1
                            assert not possible(a,u,w,b,v,r)
    assert aligned==64 and max22==16
    print('Light ordered edges by link size and degree sum',sorted(minima.items()))
    print('Distinguished neighbour tests',aligned,'maximum link with adjacent degree twos',max22)
    rows=[r for r in reader(open("domain37.csv")) if r[0]=="heavy10" and r[-1]=="36"]
    assert len(rows)==336
    print('Profiles by link size',sorted(Counter(int(r[-2]) for r in rows).items()))

if __name__=='__main__':
    check()
