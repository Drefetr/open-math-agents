"""Balance labelled heavy-light edges and common neighbours. Run without -O."""
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from endpoint44 import L, links
from triangleNine import impossible
import sys, csv

V=range(6)
pairs=list(combinations(V,2))
def graph(m):
    G=[set() for _ in V]
    for i,(x,y) in enumerate(pairs):
        if m>>i&1:
            G[x].add(y)
            G[y].add(x)
    return G

def cases(f):
    # number vertices in nondecreasing order of degree, then by membership in tens
    for m in range(32768):
        if 4*m.bit_count()>2+7*f:continue
        G=graph(m)
        d=list(map(len,G))
        if d!=sorted(d):continue
        if any(G[x]&G[y]&G[z] for x,y in pairs if y in G[x] for z in G[x]&G[y]):continue
        for T in combinations(V,f):
            if any(d[i]==d[i+1] and i in T and i+1 not in T for i in range(5)):continue
            # choose the lexicographically first upper triangle within ties
            def first():
                keys=[(d[i],i in T) for i in V]
                for p in perms(tuple(keys)):
                    if [p[x] in G[p[y]] for x,y in pairs]<[x in G[y] for x,y in pairs]:return False
                return True
            if first():yield m,T

@lru_cache(None)
def perms(keys):
    return [p for p in permutations(V) if all(keys[i]==keys[j] for i,j in enumerate(p))]

def data():
    lights=defaultdict(set)
    for g in L[:7]:
        t=sum(map(len,g))//2
        for k in range(2,7):
            for p in permutations(range(8),k):
                J=set(p)
                if any(len(h)>3 or len(h-J)>1 for x,h in enumerate(g) if x not in J):continue
                lights[pattern(g,p)].add((t,tuple(map(lambda x:len(g[x]),p))))
    forced={i:set(z) for i,t,*z in (map(int,l.split()) for l in open('tenEnds.txt'))}
    heavy=defaultdict(set)
    for d,cat in [(9,L[7:]),(10,links(10))]:
        for i,g in enumerate(cat):
            if max(map(len,g))>5:continue
            F=forced[i] if d==10 else {x for x,h in enumerate(g) if len(h)==5}
            t=sum(map(len,g))//2
            ban=[(x,y) for x,h in enumerate(g) for y in h if x<y and x not in F and y not in F
                 and (d==9 or t>=18) and impossible(g,x,y)]
            for k in range(6):
                for J in combinations(range(d),k):
                    if not F.issubset(J) or any(x not in J and y not in J for x,y in ban):continue
                    U=tuple(sorted((len(g[x]),len(g[x].intersection(J))) for x in range(d) if x not in J))
                    # Compare induced degree sequences only.
                    heavy[d,shape(g,J)].add((t,U))
    return lights,heavy

def pattern(g,J):
    return len(J),tuple(x in g[y] for x,y in combinations(J,2))
def shape(g,J):
    return tuple(sorted(len(g[x].intersection(J)) for x in J))

def columns(f,m,T,db):
    G=graph(m)
    lights,heavy=db
    parts=[[] for i in range(7)]
    for k in range(2,7):
        for J in combinations(V,k):
            for t,D in lights[pattern(G,J)]:
                parts[6].append((t,tuple((v,p,len(G[v].intersection(J))) for v,p in zip(J,D))))
    for v in V:
        d=9+(v in T)
        s=len(G[v])+len(G[v].intersection(T))
        for t,U in heavy[d,shape(G,G[v])]:
            if d==10 and not 28<=15+f//2+t-s<=38:continue
            parts[v].append((t,tuple((v,p,j) for p,j in U)))
    return parts

def screen(parts):
    while all(parts):
        L0=set(z for _,u in parts[6] for z in u)
        H0=set(z for C in parts[:6] for _,u in C for z in u)
        old=sum(map(len,parts))
        for v in range(7):
            allowed=L0 if v<6 else H0
            parts[v]=[(t,u) for t,u in parts[v] if allowed.issuperset(u)]
        if old==sum(map(len,parts)):return True
    return False

def price(parts):
    import numpy as np
    from scipy.optimize import linprog
    # search directly for integer-roundable separating prices
    flags=sorted(set(z for _,u in parts[6] for z in u))
    X=[];Y=[]
    for v,C in enumerate(parts):
        for t,u in C:
            X.append([(1 if v==6 else -1)*u.count(z) for z in flags]+[-int(w==v) for w in range(7)])
            Y.append(-t)
    obj=[0]*len(flags)+[1]*6+[17]
    sol=linprog(obj,A_ub=X,b_ub=Y,bounds=[(-100,100)]*len(flags)+[(None,None)]*7,method='highs',options={'threads':1})
    assert sol.success
    return {z:round(10000*x) for z,x in zip(flags,sol.x) if round(10000*x)}

def upper(parts,P):
    return sum((17 if v==6 else 1)*max(10000*t+(1 if v==6 else -1)*sum(P.get(z,0) for z in U)
                                      for t,U in C) for v,C in enumerate(parts))


def verify(db):
    prices={}
    for line in open('sixPrices.txt'):
        a=line.split()
        f,m=map(int,a[:2])
        key=f,m,tuple(map(int,a[2:2+f]))
        assert key not in prices
        prices[key]=int(a[2+f]),{tuple(map(int,z[:3])):int(z[4:]) for z in a[3+f:]}
    for f in (2,4,6):
        count=Counter()
        for m,T in cases(f):
            C=columns(f,m,T,db)
            if not screen(C):
                count['empty']+=1
                continue
            target=10000*(285+3*f//2)
            if upper(C,{})<target:
                count['plain']+=1
                continue
            if (f,m,T) not in prices:
                assert f==6
                count['open']+=1
                print('unresolved',m,sorted(map(len,graph(m))))
                continue
            gap,P=prices.pop((f,m,T))
            assert upper(C,P)-target==gap<0
            count['price']+=1
        print(f,count)
        assert tuple(count[k] for k in ('empty','plain','price','open'))=={
            2:(58,1,37,0),4:(112,3,444,0),6:(15,1,85,18)}[f]
    assert not prices

if __name__=='__main__':
    assert __debug__
    verify(data())
