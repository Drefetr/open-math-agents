"""Reverse link tests and integer certificate. Run via replayTen.sh."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("Enable assertions")
G = [list(map(int,line.split()))[1:] for line in open("links19.txt")]

def arc(row):
    i,d,t,m,f=row
    return tuple((8+(m>>j&1)+(f>>j&1),a.bit_count()-(a&m).bit_count(),
                  (a&m).bit_count()-(a&f).bit_count(),(a&f).bit_count())
                 for j,a in enumerate(G[i]))

def certificate(rows,cap):
    # A stored fee is zero if absent. Add one to each corner for rounding.
    fees=defaultdict(int)
    for line in open("fees106_8.txt"):
        *key,value=map(int,line.split())
        assert len(key) in (5,9) and tuple(key) not in fees
        fees[tuple(key)]=value
    best={d:-10**15 for d in (8,9,10)}
    offers=defaultdict(set)
    def charge(x,y,z):
        return 1+fees[(x,*min(y,z),*max(y,z))]
    for row in rows:
        i,x,t,m,f=row
        labels=arc(row)
        score=t*1000000
        for j,y in enumerate(labels):
            if y[0]!=x:
                score+=(1 if x<y[0] else -1)*fees[(min(x,y[0]),max(x,y[0]),*y[1:])]
            for k in range(j):
                if G[i][j]>>k&1:
                    z=labels[k]
                    score+=charge(x,y,z)
                    offers[x,y,z[0]].add(z[1:])
                    offers[x,z,y[0]].add(y[1:])
        best[x]=max(best[x],score)
    count=0
    for (x,y,d),tails in list(offers.items()):
        a=(x,*y[1:])
        for tail in tails:
            z=(d,*tail)
            b=(x,*tail)
            for opp in offers[y[0],a,d]&offers[d,b,y[0]]:
                if any(i+j+k>n for i,j,k,n in zip(a[1:],b[1:],opp,cap)):continue
                assert charge(x,y,z)+charge(y[0],a,(d,*opp))+charge(d,b,(y[0],*opp))>=0
                count+=1
    assert all(best[x]>-10**15 for x in best)
    upper=sum(best[x]*cap[x-8] for x in best)
    print("Ordered corners",count,"vertex ceilings",best,"upper",upper,flush=True)
    assert upper<3*106*1000000

def refine(rows,cap):
    labels={w:arc(w) for w in rows}
    # Fast preliminary test. A realised edge has a reverse incidence.
    while rows:
        reverse={(y[0],(w[1],*y[1:])) for w in rows for y in labels[w]}
        keep=[w for w in rows if all((w[1],y) in reverse for y in labels[w])]
        if len(keep)==len(rows): break
        rows=keep
    def star(w):
        i,d,t,m,f=w
        p=(d-m.bit_count(),m.bit_count()-f.bit_count(),f.bit_count())
        return tuple((d,labels[w][j],p,tuple(sorted(labels[w][k] for k in range(d) if a>>k&1)))
                     for j,a in enumerate(G[i]))
    stars={w:star(w) for w in rows}
    while rows:
        by=defaultdict(set)
        third=defaultdict(set)
        for w in rows:
            for x,y,p,edges in stars[w]:
                by[x,y].add((p,edges))
                for z in edges:
                    third[x,y,z].add(p)
        @lru_cache(None)
        def can(x,d,a,p,q,v,u):
            # x and d are endpoint degrees, a is their common-neighbour vector.
            if u[0]!=v[0]: return False
            c=tuple(a[i]+v[i+1]+u[i+1] for i in range(3))
            if any(b>m for b,m in zip(c,cap)): return False
            return any(all(P+Q+b-e<=m for P,Q,b,e,m in zip(p,q,l,c,cap))
                       for l in third.get((v[0],(x,*v[1:]),(d,*u[1:])),()))
        @lru_cache(None)
        def supported(x,y,p,edges):
            d=y[0]
            a=y[1:]
            z=(x,*a)
            for q,other in by.get((d,z),()):
                if any(b+c-e>m for b,c,e,m in zip(p,q,a,cap)):continue
                ways={0}
                for v in edges:
                    good=[1<<j for j,u in enumerate(other) if can(x,d,a,p,q,v,u)]
                    ways={m|u for m in ways for u in good if not m&u}
                    if not ways:break
                if ways:return True
            return False
        keep=[w for w in rows if all(supported(*v) for v in stars[w])]
        if len(rows)==len(keep):break
        rows=keep
    return rows

profiles=defaultdict(set)
for line in Path("tenPrecolour.csv").read_text().splitlines()[1:]:
    a,b,f,j,k,t,e,u=map(int,line.split(','))
    profiles[96+b//2+f,f].add((j,k,t))
R=[tuple(map(int,line.split())) for line in open(sys.argv[1])]
for M,F in [(105,i) for i in range(1,7)]+[(106,9),(106,8)]:
    B=2*(M-96-F)
    A=24-F-B
    cap=A,B,F
    rows=[]
    for i,d,t,m,f,low in R:
        if low>M:continue
        k=f.bit_count()
        j=m.bit_count()-k
        if j+(d==9)>B or k+(d==10)>F or d-j-k+(d==8)>A:continue
        if d==10 and (j,k,t) not in profiles[M,F]:continue
        rows.append((i,d,t,m,f))
    start=Counter(w[1] for w in rows)
    rows=refine(rows,cap)
    print(M,F,tuple(start[d] for d in (8,9,10)),"->",tuple(sum(w[1]==d for w in rows) for d in (8,9,10)),flush=True)
    if (M,F)==(106,8):
        certificate(rows,cap)
    else:
        assert not any(w[1]==10 for w in rows)
print("All eight populations excluded")

# Rows for the remaining populations, before further compatibility checks.
lines=Path("tenPrecolour.csv").read_text().splitlines()
kept=[lines[0]]
latest=Counter()
for line in lines[1:]:
    a,b,f,j,k,t,e,u=map(int,line.split(','))
    M=96+b//2+f
    if M==105 or (M==106 and f>=8):continue
    latest[M,f]+=1
    kept.append(line)
assert len(latest)==23
for M in (106,107,108):
    print(M,sorted((f,c) for (m,f),c in latest.items() if m==M))
print("Remaining profiles",len(kept)-1)
if len(sys.argv)>2:Path(sys.argv[2]).write_text("\n".join(kept)+"\n")
