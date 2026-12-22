"""H40, I=126 and M=126. Python 3.10+, integers. See Crossing.md."""
from functools import cache
from itertools import combinations_with_replacement as multisets, combinations, product
from pathlib import Path
import csv
if not __debug__: raise RuntimeError("assertions required")
F = {8:48,9:58,10:69,11:78,12:90,13:107}
price = {8:144,9:215,10:240,11:240,12:240}
D = tuple(price)
listing={}
def check_floor():
    for d, z, caps in zip(F,(17,13,8,5,2,0),([21,40],[18,26,30],[24,30,33,35],[22,26],[],[])):
        listing[d]=(z,caps)
        assert F[d] == min(c+max(c,2*c-(caps[i] if i<len(caps) else d*min(5,14-d)))
                           for i,c in enumerate(range(40-z,41)))
def pay(d,P,extend):
    if d+len(P)>13: return 100000
    extra=0
    if extend and P:
        z,caps=listing[d]
        extra=min(c+max(c,2*c-(caps[i] if i<len(caps)else d*min(5,14-d)))
                  for i,c in enumerate(range(40-z+len(P),41)))-F[d]
    return (60//(13-d))*max([extra]+[F[d+r]-F[d]-2*sum(13-x for x in sorted(P,reverse=True)[:r])+r-1
                                  for r in range(1,len(P)+1)])
def base(p):
    return 360-sum(price[d] for d in p)
def pure(p,extend):
    k=len(p)
    h=max(0,sum(p)-27+k)
    cost=60*h
    if k==2:
        cost=min(120,pay(p[0],p[1:],extend)+pay(p[1],p[:1],extend))
    if k==3:
        opts=[]
        for mask in range(8):
            g=mask.bit_count()
            extra=sum(pay(d,tuple(w for l,w in enumerate(p)
                   if l!=i and not(mask>>(3-l-i)&1)),extend) for i,d in enumerate(p))
            opts.append(extra+60*min(max(h,2*g),1+max(h,2+g),2+max(h,4)))
        cost=max(cost,min(opts))
    return cost+base(p)
@cache
def links(q,t):
    # Produce all triangle-free nonbipartite links on q+t vertices.
    n=q+t
    data=set()
    for c in (5,7):
        if c>n:continue
        for m in range(1<<c):
            if m.bit_count()>q or c-m.bit_count()>t:continue
            mask=m|(((1<<(q-m.bit_count()))-1)<<c)
            def walk(g):
                if len(g)==n:
                    z=[(g[x]&mask).bit_count() for x in range(n) if mask>>x&1]
                    e=sum((g[x]&~mask).bit_count() for x in range(n) if not(mask>>x&1))//2
                    data.add((sum(u>=2 for u in z),z.count(1),sum(z)//2,e))
                    return
                s=len(g)
                for l in range(1<<s):
                    if all(not(l & z) for i,z in enumerate(g) if l>>i&1):
                        walk([z|((l>>i&1)<<s) for i,z in enumerate(g)]+[l])
            walk([(1<<((i+1)%c))|(1<<((i-1)%c)) for i in range(c)])
    return data
@cache
def patterns(q,t,tri):
    return sorted({(r,o,e)for r,o,e,z in links(q,t) if z==tri})
@cache
def cost(C,B,t,tri,bip,z):
    # eta>=h. For fixed eta, T >= max(0,2eta-L).
    # Bound eta plus marked singles by independent linear floors.
    q=len(C)
    L=sum(C)+sum(B)
    k=q+len(B)
    b=120
    best=1000000
    for r,o,e in patterns(q,t,tri):
        h=max(0,L-27+k-r-o)
        own=sum(60//(13-d) for d in C[:r+o]) if bip else sum(20//(13-d) for d in C[:o])
        loss=max((sum(C)+o+1)//2,h+o)
        T=max(0,2*h-L)
        basic=60*(loss+T)+b*r
        private=(60-z)*loss+(60-z//2)*T+(120-z)*r+z*sum(C)
        best=min(best,max(basic,private)+own)
    return best+base(C+B)
@cache
def gap(q,t,tri,bip,z):
    if not patterns(q,t,tri):return 1000000
    return min(cost(C,B,t,tri,bip,z)
            for k in range(q,8) for C in multisets(D,q) for B in multisets(D,k-q))
def mixed_graphs():
    for m in range(2,6):
        seen=set()
        edges=list(combinations(range(m),2))
        for mask in range(1<<len(edges)):
            g=[set() for i in range(m)]
            for l,(i,j) in enumerate(edges):
                if mask>>l&1:g[i].add(j);g[j].add(i)
            if any(all(j in g[i] for i,j in combinations(z,2)) for z in combinations(range(m),4)):continue
            u=[sum(j in g[i] for i,j in combinations(s,2))for s in g]
            bip=not any(u) # flag that the whole mixed graph is triangle-free
            for h in product((5,6,7),repeat=m):
                if any(h[i]==h[j]==5 for i,s in enumerate(g)for j in s):continue
                res=set(range(m)); peel={}
                while res:
                    i=min(res,key=lambda i:h[i]-len(g[i]-res))
                    d=h[i]-len(g[i]-res)
                    if d<5:break
                    if d>5:
                        for l in res:peel[l]=set(res)
                        res=set();break
                    peel[i]=set(res)
                    res.remove(i)
                if res:continue
                a=tuple(sorted((d-len(s),len(s&peel[i]),sum(j in g[l]for l,j in combinations(s&peel[i],2)))for i,(d,s) in enumerate(zip(h,g))))
                c=sum(x[0] for x in a)
                if c>19 or c<max(3*m+2,10*m-sum(h)):continue
                if (a,bip) in seen:continue
                seen.add((a,bip))
                yield c,a,bip
def check():
    check_floor()
    path=Path(__file__).with_name('Populations.csv')
    with path.open() as file:
        populations={int(i):tuple(map(int,p)) for m,i,*p in list(csv.reader(file))[1:] if m=='126'}
    assert len(populations)==49
    for extend in (False,True):
        price.update({8:162,9:225} if extend else {8:144,9:215})
        gap.cache_clear()
        cost.cache_clear()
        exception=135 if extend else 120
        for k in range(8):
            for p in multisets(D,k):
                assert pure(p,extend)>=0,p
                assert base(p)+60*max(0,sum(p)-27+k)>=-exception
        # eta + T >= 2L - 81.
        big=1800+60 if extend else 2000
        for k in range(8,14):
            assert 360+min(120*d-price[d]for d in D)*k-81*60>=big
        co=[(13-d)*(120*d-price[d])-60*F[d] for d in D]
        slack=min(120*d-price[d] for d in D)
        bare=2*min(x-y for x,y in zip(co,co[1:]))-8*exception
        bound={i:40*360+sum(x*s for x,s in zip(p,co)) for i,p in populations.items()}
        cap=max(bound.values())
        assert (cap,slack,bare)==((1830,798,1260) if extend else (2620,816,1480))
        if not extend:
            best={}
            for c,a,bip in mixed_graphs():
                bonus=2*((30 if bip else 20)//len(a))
                val=sum(min(big,gap(q,t,z,bip,bonus)) for q,t,z in a)
                best[c]=min(best.get(c,10**9),val)
            print('At least two mixed highs',sorted(best.items()))
            assert min(best.values())>cap
        else:
            # z=60 and pay own incidences from the extra M+R credit.
            lowest=min(gap(q,0,0,True,60)for q in (5,6,7))
            print('One mixed high', min(big,lowest))
            assert min(big,lowest)>cap
            assert 3*slack>cap and 2*bare>cap and bare+slack>cap
            print('All pure: possible (bare,slack) are (0,0),(0,1),(0,2),(1,0)')
    return True
if __name__=='__main__': check()
