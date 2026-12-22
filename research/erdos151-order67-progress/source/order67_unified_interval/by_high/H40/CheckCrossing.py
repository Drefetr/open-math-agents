"""Independent replay of Crossing.md. Python >= 3.10. Uses no Crossing.py tables."""
import csv
from pathlib import Path
from itertools import combinations as pairs, combinations_with_replacement as choose, product
from functools import cache
from collections import defaultdict
if not __debug__:raise RuntimeError("assertions required")

ranges=range(8,13)
private={8:[21,40]+[40]*16,9:[18,26,30]+[45]*11,10:[24,30,33,35]+[40]*5,
         11:[22,26,33,33,33,33],12:[24]*3,13:[13]}
@cache
def floor(d,l=0):
    return min(c+max(c,2*c-cap) for w,cap in enumerate(private[d][::-1])
               if (c:=40-w+l)<=40)
def value(d,single):
    return ((162,225) if single else (144,215))[d-8] if d<10 else 240
@cache
def gain(d,P,single):
    if d+len(P)>13:return 10**6
    a=floor(d,len(P)) if single else floor(d)
    for i in range(1,len(P)+1):
        for S in pairs(P,i):
            a=max(a,floor(d+i)-sum(26-2*x for x in S)+(i==2))
    return (a-floor(d))*60//(13-d)

def check_pure(single):
    for k in range(8):
        for p in choose(ranges,k):
            need=sum(value(d,single) for d in p)-360
            if 60*max(0,sum(p)-27+k)>=need:continue
            assert need-60*max(0,sum(p)-27+k)<=(135 if single else 120)
            assert k in (2,3)
            lim=(need+59)//60
            # Exclusive Venn cells, no prior pair/triangle inequalities.
            for triple in range(lim//3+1 if k==3 else 1):
                for nums in product(range(lim),repeat=1 if k==2 else 3):
                    loss=sum(nums)+3*triple
                    if loss>=lim or sum(p)-sum(nums)-2*triple>27-k:continue
                    pmt=0
                    for i,d in enumerate(p):
                        add=tuple(d2 for j,d2 in enumerate(p)
                                  if j!=i and triple+nums[0 if k==2 else 3-i-j]<2)
                        pmt+=gain(d,add,single)
                    assert pmt+60*loss>=need
    for k in range(8,14):
        for p in choose(ranges,k):
            assert 360+60*(2*sum(p)-81)-sum(value(d,single) for d in p)>=(1860 if single else 2000)

def link_signatures():
    # All labelled triangle-free graphs, starting at an empty graph.
    out=defaultdict(set)
    def add(g):
        n=len(g)
        if n>=5:
            # Colour vertices along a breadth-first forest.
            col=[-1]*n
            odd=False
            for i in range(n):
                if col[i]>=0:continue
                todo=[i]; col[i]=0
                for j in todo:
                    for a in range(n):
                        if not g[j]>>a&1:continue
                        if col[a]<0:
                            col[a]=1-col[j];todo.append(a)
                        if col[a]==col[j]:odd=True
            if odd:
                for t in range(min(n,4)+1):
                    q=n-t
                    a=[(p>>t).bit_count() for p in g[t:]]
                    z=sum((p%2**t).bit_count()for p in g[:t])//2
                    out[q,t,z].add((sum(x>1 for x in a),a.count(1)))
        if n==7:return
        for s in range(2**n):
            if all(not(p&s) for j,p in enumerate(g) if s>>j&1):
                add([p+(((s>>j)&1)<<n)for j,p in enumerate(g)]+[s])
    add([])
    return out

@cache
def options(k,single):
    # Sum the prices by degree sum, retaining largest aggregate.
    out={}
    for d in choose(ranges,k):
        out[sum(d)]=max(out.get(sum(d),0),sum(value(x,single) for x in d))
    return out
@cache
def mixed(q,t,z,m,free):
    single=m==1
    unit=2*((30 if free else 20)//m)
    best=1860 if single else 2000
    for r,o in signatures[q,t,z]:
        for C in choose(ranges,q):
            a=sum(C)
            paid=sorted((60 if free else 20)//(13-d) for d in C)
            entry=360-sum(value(d,single)for d in C)+sum(paid[:r+o if free else o])
            for b in range(8-q):
                for B,credit in options(b,single).items():
                    L=a+B
                    # Directly minimise over all possible overlaps.
                    start=max(0,L+q+b-r-o-27)
                    for eta in range(start,L+1):
                        T=max(0,2*eta-L)
                        if entry-credit+60*(eta+T+o+2*r)>=best:break
                        # More marked singles, repeats or higher T cannot help.
                        M=max(o,a-2*eta)
                        J=max(0,a-eta-M-r-T//2)
                        best=min(best,entry-credit+60*(eta+T+M+2*r)+unit*J)
    return best

def scan():
    out={}
    for m in range(1,6):
        slots=list(pairs(range(m),2))
        for bits in range(2**len(slots)):
            edges={e for i,e in enumerate(slots)if bits>>i&1}
            def count(a):return sum(i in a and j in a for i,j in edges)
            if any(count(a)==6 for a in pairs(range(m),4)):continue
            tf=all(count(a)<3 for a in pairs(range(m),3))
            N=[{j for j in range(m)if (min(i,j),max(i,j))in edges}for i in range(m)]
            # Sorted total degrees suffice because all labellings are enumerated.
            for h in choose((5,6,7),m):
                c=sum(h)-2*len(edges)
                if c>19 or c<max(3*m+2,10*m-sum(h)):continue
                live=set(range(m))
                q=[d-len(s) for d,s in zip(h,N)]
                s=0
                while live:
                    deg={i:q[i]+len(N[i]&live)for i in live}
                    if min(deg.values())<5:break
                    remove={i for i in live if deg[i]==5}
                    if count(remove):break
                    if not remove:remove=set(live)
                    for i in remove:
                        a=N[i]&live
                        s+=mixed(q[i],len(a),count(a),m,tf)
                    live-=remove
                if not live:
                    out[c]=min(out.get(c,10**9),s)
                    assert s>(1830 if m==1 else 2620)
    print('Independent lower bounds', sorted(out.items()))
if __name__=='__main__':
    path=Path(__file__).with_name('Populations.csv')
    with path.open() as f:
        rows=[p for e,i,*p in list(csv.reader(f))[1:]if e=='126']
    assert len(rows)==49
    for one,limit,ex,fee,edge in [(True,1830,135,798,1260),(False,2620,120,816,1480)]:
        check_pure(one)
        F={d:(13-d)*(120*d-value(d,one))-60*floor(d) for d in ranges}
        assert all(sum(F[d]*int(n)for d,n in zip(ranges,p))+14400<=limit for p in rows)
        assert all(120*d-value(d,one)>=fee for d in ranges)
        assert all(2*(F[d]-F[d+1])-8*ex>=edge for d in range(8,12))
    signatures=link_signatures()
    scan()
