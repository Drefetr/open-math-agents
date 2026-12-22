"""Check Population16.csv with integer arithmetic and the No13 local tests."""
import csv
from pathlib import Path
from itertools import combinations,product
from collections import Counter
from No13 import P,forcing_paths,passes,forbidden


def small(g,opp):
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
        if d==9 and bad:
            continue
        must=bad if d==8 else {i for i,N in enumerate(g) if len(N)==5}
        pf=list(lab.values()).count((4,0)) if d==8 else 0
        mixed=len(m) if d==8 else len(m)-9
        candidates.append((m,s,must,pf,mixed))
    for x,Y in enumerate(g):
        for y in Y:
            if y>x and any(not {x,y}&v[0] for v in candidates) and P.impossible(g,x,y):
                candidates=[v for v in candidates if {x,y}&v[0]]
    if not candidates:
        return
    edges,blocked=P.blocked(g)
    groups={(x,y):P.pair_blocks(g,edges,blocked,x,y) for x,y in edges}
    for m,s,must,pf,mixed in candidates:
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
        paths=list(forcing_paths(edges,D))
        n=31
        for k in range(len(must),len(m)+1):
            for other in combinations(m-must,k-len(must)):
                while n>=25 and passes(g,m,must|set(other),paths,n):
                    yield n,(d,mixed,k,pf,s)
                    n-=1
                if n<25:
                    break
            if n<25:
                break


def large():
    for d in range(10,13):
        for q in range(d+1):
            L=d-q
            for t in range(10,[20,26,31][d-10]+1):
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
                        yield d,-L,0,-pf,s


def columns():
    P.L=P.links()
    assert [len(g) for g in P.L[:68]]==[8]*7+[9]*61
    opp=P.allroot(P.L[:7],4)
    big=set(large())
    result={n:big.copy() for n in range(25,32)}
    for g in P.L[:68]:
        for n,r in small(g,opp):
            result[n].add(r)
    return result


def admissible(rows,pop):
    n=sum(pop)
    N=pop[1]
    K=sum(pop[2:])
    for d,m,k,p,s in rows:
        if not pop[d-8]:
            continue
        h=m if d==8 else d+m
        if h>N+K-(d>=9) or d-h>pop[0]-(d==8) or k>K:
            continue
        if d<=9:
            k=max(k,h-N+(d==9))
        u=m-(k if d==8 else 0) if d<=9 else 0
        v=-k if d==9 else h if d>=10 else 0
        yield d,m,u,v,p,s


def populations():
    for n in range(25,32):
        for a,b,c in product(range(9),range(6),range(5)):
            N=16-2*a-3*b-4*c
            if N<0 or (a+b+c==0 and n<=28) or 513*(a+b)+1400*c>24072-760*n:
                continue
            yield n,(n-N-a-b-c,N,a,b,c)


def main():
    rows=columns()
    with Path(__file__).with_suffix('.csv').open() as f:
        data=list(csv.reader(f))[1:]
    counts=Counter()
    for (n,pop),r in zip(populations(),data,strict=True):
        assert tuple(map(int,r[:6]))==(n,*pop)
        counts[n,r[6]]+=1
        if r[6]=='open':
            assert not any(r[7:])
            continue
        assert r[6]=='excluded'
        scale,*A,C,D,F,U=map(int,r[7:])
        assert len(A)==5 and scale>0 and min(D,F,U)>=0
        assert sum(a*b for a,b in zip(A,pop))>scale*(24072-760*n)
        for d,m,u,v,p,s in admissible(rows[n],pop):
            assert A[d-8]+C*m+D*u+F*v+U*p<=scale*s
    for n in range(25,32):
        print(n,counts[n,'open'],'open,',counts[n,'excluded'],'locally excluded')


if __name__=='__main__':
    main()
