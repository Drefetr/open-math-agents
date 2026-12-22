"""Integer degree-13 exclusion at excess 16. Independent of LP libraries."""
from itertools import combinations
from collections import Counter
from No14 import P,forcing_paths

# n, lower and upper bounds on K, followed by coefficients in No13.md
prices=[
    (25,1,3,232,-172,-87,58,88,34,2772,-249),
    (25,4,6,576,-1094,-144,0,144,39,5437,685),
    (26,1,6,56,22,-21,14,71,27,2502,3),
    (27,1,2,0,176,0,0,176,0,2073,-668),
    (27,3,6,0,0,0,0,0,0,2014,513),
    (28,1,1,0,0,0,0,0,16,2280,513),
    (28,2,6,0,0,0,0,0,0,1767,513)
]
forbidden={(3,0),(4,0),(4,1),(4,2)}


def pricescore(row,d,m,u,v,p):
    n,low,high,A,B,C,D,F,U,V,G=row
    assert min(D,F,U,V)>=0
    return A+B*(d-8)+C*m+D*u+F*v+U*p+V*(d==13)+G*(d>=10)


def passes(g,m,f,paths,n):
    for X in paths:
        Z=set(range(len(g)))-X-m
        while True:
            old=len(Z)
            for i in m-X-f:
                if g[i]&Z:
                    Z.add(i)
            if old==len(Z):
                break
        z=len(Z)
        if z>n-19:
            return False
        paid=sum(7+(i in m)-len(g[i]) for i in Z)
        extra=max(r*z-max(0,r-2*(r*r//3)) for r in range(n-18-z))
        if paid>16-(len(g)-8)-len(m)-len(f)+extra:
            return False
    return True


def small(g,opp,counts):
    d=len(g)
    t=sum(map(len,g))//2
    candidates=[]
    for w in range(1<<d):
        m=set(P.bits(w))
        if any(i not in m and (len(N)>4 or d==8 and (len(N)>3 or len(N-m)>1))
               for i,N in enumerate(g)):
            continue
        lab={i:(len(N),len(N&m)) for i,N in enumerate(g) if (i in m)==(d==8)}
        s=488+1680*(d-8)-104*t+(1 if d==8 else -1)*sum(P.PRICE[p][j] for p,j in lab.values())
        if s<0:
            continue
        bad={i for i,z in lab.items() if z in forbidden}
        must=bad if d==8 else {i for i,N in enumerate(g) if len(N)==5}
        pf=list(lab.values()).count((4,0)) if d==8 else 0
        mixed=len(m) if d==8 else len(m)-9
        failed=[]
        for row in prices:
            k=len(must)
            if k<=row[2] and pricescore(row,d,mixed,mixed-(k if d==8 else 0),
                                          -k if d==9 else 0,pf)>s:
                failed.append(row)
        if failed or d==9 and bad:
            candidates.append((m,s,bad,must,pf,mixed,failed))
    for x,Y in enumerate(g):
        for y in Y:
            if y>x and any(not {x,y}&v[0] for v in candidates) and P.impossible(g,x,y):
                candidates=[v for v in candidates if {x,y}&v[0]]
    if not candidates:
        return
    edges,blocked=P.blocked(g)
    groups={(x,y):P.pair_blocks(g,edges,blocked,x,y) for x,y in edges}
    for m,s,bad,must,pf,mixed,failed in candidates:
        D=set(blocked)
        while D:
            old=len(D)
            for x,y in edges:
                if not m&{x,y}:
                    P.sieve(D,*groups[x,y])
            if old==len(D):
                break
        if not D or any(i not in m and len(N)==4 and
                        not P.obstruction(4,set(P.families(g,i,4)),opp)
                        for i,N in enumerate(g)):
            continue
        assert d==8 or not bad
        paths=list(forcing_paths(edges,D))
        for row in failed:
            counts[row[0],d]+=1
            for k in range(len(must),min(len(m),row[2])+1):
                if pricescore(row,d,mixed,mixed-(k if d==8 else 0),-k if d==9 else 0,pf)<=s:
                    break
                for other in combinations(m-must,k-len(must)):
                    assert not passes(g,m,must|set(other),paths,row[0])


def large():
    minima={}
    for d in range(10,14):
        for q in range(d+1):
            L=d-q
            for t in range(10,[20,26,31,37][d-10]+1):
                for h in range(2*q,(d-4)*q+1):
                    miss=4*L-2*t+h
                    if not 0<=miss<=2*L:
                        continue
                    if q:
                        r=(h+q-1)//q
                        if t>r+min(d-1-r,q-1)*(d-4)+max(0,d-r-q)*4:
                            continue
                    for j in range(q*q//4+1):
                        cut=h-2*j
                        if not 0<=cut<=min(q*L,4*L):
                            continue
                        pf=max(0,L-miss-cut)
                        s=max(513,488+1680*(d-8)-104*t-276*L+66*miss+22*cut)
                        minima[d]=min(minima.get(d,s),s)
                        for row in prices:
                            assert pricescore(row,d,-L,0,q,-pf)<=s
    return minima


def main():
    P.L=P.links()
    assert [len(g) for g in P.L[:68]]==[8]*7+[9]*61
    opp5=P.allroot(P.L[7:68],5)
    assert not P.obstruction(5,opp5,opp5)
    for p in (2,3,4):
        for j,c in enumerate(P.PRICE[p]):
            assert c<=276-66*(4-p)-22*j
    print('Large degree minima',large())
    counts=Counter()
    opp=P.allroot(P.L[:7],4)
    for g in P.L[:68]:
        small(g,opp,counts)
    print('Path tests by order and degree',dict(counts))
    for n in range(25,29):
        for K in range(1,7):
            row,=[row for row in prices if row[0]==n and row[1]<=K<=row[2]]
            _,_,_,A,B,C,D,F,U,V,G=row
            assert n*A+16*B+V+K*G>24072-760*n
    print('No degree thirteen at excess sixteen')


if __name__=='__main__':
    main()
