"""Direct high projection for the two-C, three grade-nine case, nine X."""
from collections import Counter
from functools import cache
import argparse
from itertools import combinations, permutations, product

X = tuple(range(9))
C0,C1,L0,L1,L2=range(9,14)
GEN = (C0,C1,L0,L1,L2)
EDGES = tuple(combinations(GEN,2))
PAIRS = tuple((i,j) for i in GEN for j in GEN if i<=j)
ALL=(1<<14)-1
XM=(1<<9)-1
CM=(1<<C0)|(1<<C1)
GM=ALL^XM


def mask(nodes):
    return sum(1<<i for i in nodes)


def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b


def add(adj,i,j):
    adj[i]^=1<<j
    adj[j]^=1<<i


def normalize(mask_edges, symmetry):
    return min(tuple(sorted(tuple(sorted((p[i-C0],p[j-C0]))) for i,j in mask_edges))
               for p in symmetry)


def generic_graphs(a):
    symmetry=tuple(c+l+r for c in permutations(GEN[:2])
                   for l in permutations(GEN[2:2+a]) for r in permutations(GEN[2+a:]))
    h=(5,5)+(2,)*a+(3,)*(3-a)
    for m in range(1<<len(EDGES)):
        links=tuple(EDGES[k] for k in bits(m))
        adj=[0]*14
        for i,j in links:
            add(adj,i,j)
        if any(adj[i]&adj[j] for i,j in links):
            continue
        if any((adj[i]&CM).bit_count()>1 for i in GEN[2:]):
            continue
        old=tuple(deg-adj[i].bit_count() for i,deg in zip(GEN,h))
        if min(old)<0 or sum(old)>18 or sum(old)%2 or max(old)>9:
            continue
        if normalize(links,symmetry)!=links:
            continue
        yield tuple(adj),old


@cache
def partitions(total,k,lo=1):
    if k==0:
        return ((),) if total==0 else ()
    return tuple((i,)+tail for i in range(lo,total//k+1)
                 for tail in partitions(total-i,k-1,i))


@cache
def cycles(total,lo=4):
    if total==0:
        return ((),)
    return tuple((i,)+tail for i in range(lo,total+1) for tail in cycles(total-i,i))


def x_graphs(fixed,old):
    # A path component has two stubs; a single X must have C plus a grade-nine mate.
    p=sum(old)//2
    possible=tuple((i,j) for i,j in PAIRS if old[i-C0] and old[j-C0])
    single=tuple((i,j) for i,j in possible if i<=C1<j and not (fixed[i]&1<<j))
    pair=tuple((i,j) for i,j in possible if i!=j)

    def stubs(lens,ind,left,seen):
        if ind==len(lens):
            if not any(left):
                yield seen
            return
        options = single if lens[ind]==1 else pair if lens[ind]==2 else possible
        for ij in options:
            if ind and lens[ind]==lens[ind-1] and ij<seen[-1]:
                continue
            i,j=(u-C0 for u in ij)
            if not left[i] or not left[j] or (i==j and left[i]<2):
                continue
            left[i]-=1
            left[j]-=1
            yield from stubs(lens,ind+1,left,seen+(ij,))
            left[i]+=1
            left[j]+=1

    for n in range(p,10):
        for cs in cycles(9-n):
            for lens in partitions(n,p):
                for labels in stubs(lens,0,list(old),()):
                    adj=list(fixed)
                    start=0
                    for m,(left,right) in zip(lens,labels):
                        for q in range(start,start+m-1):
                            add(adj,q,q+1)
                        add(adj,start,left)
                        add(adj,start+m-1,right)
                        start+=m
                    for m in cs:
                        for j in range(m):
                            add(adj,start+j,start+(j+1)%m)
                        start+=m
                    yield tuple(adj)


@cache
def forms(a):
    cs=(6,6)+(7,)*a+(6,)*(3-a)
    rows=[]
    for k in (4,5,6):
        ps=((),) if k==6 else ((C0,),(C1,)) if k==5 else tuple(product(GEN[:2],GEN[2:]))
        for pos in ps:
            d=sum(8-cs[i-C0] for i in pos)
            raw=1 if k==5 else 0
            for xx in combinations(X,k):
                rows.append((mask(xx+pos),d,raw))
    return tuple(rows)


def has_all_options(adj,a):
    found=0
    for s,d,raw in forms(a):
        if any(adj[i]&s for i in bits(s)):
            continue
        off=ALL^s
        possible=mask(i for i in bits(off&XM&~found) if not adj[i]&off)
        if not possible:
            continue
        cross=tuple((adj[i]&s).bit_count() for i in bits(off))
        sig=sum(max(0,2-x) for x in cross)
        exc=sum(max(0,x-2) for x in cross)
        if d+sig<=4 and exc<=raw:
            found|=possible
            if found==XM:
                return True
    return False


EXPECTED=((0,0,0,0),(82,39,1982,0),(0,0,0,0),(34,31,881,0))


def check(a):
    counts=Counter()
    base_c=(6,6)+(7,)*a+(6,)*(3-a)
    delta=tuple(8-c for c in base_c)
    for gg,old in generic_graphs(a):
        counts['gen']+=1
        own=sum((4 if i<=C1 else -1 if i<L0+a else -6)
                +sum(delta[j-C0] for j in bits(gg[i])) for i in GEN)
        cap=min(34-own,(265-72-sum(base_c))//4-18)
        if sum(d*x for d,x in zip(delta,old))>cap:
            continue
        counts['admitted_gen']+=1
        for adj in x_graphs(gg,old):
            counts['graph']+=1
            counts['local']+=has_all_options(adj,a)
    actual=tuple(counts[k] for k in ('gen','admitted_gen','graph','local'))
    assert actual==EXPECTED[a], (a,actual)
    print(a,actual,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('a',type=int,choices=range(4),nargs='?')
    args=p.parse_args()
    for a in range(4) if args.a is None else (args.a,):
        check(a)
