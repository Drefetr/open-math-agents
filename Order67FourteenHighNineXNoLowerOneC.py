"""Direct high projection for one C in the nine-X no-lower case."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import argparse

X=tuple(range(9))
GEN=tuple(range(9,14))
C=GEN[0]
EDGES=tuple(combinations(GEN,2))
PAIRS=tuple((i,j) for i in GEN for j in GEN if i<=j)
ALL=(1<<14)-1
XM=(1<<9)-1
GM=ALL^XM
LABELS={'C':(11,6,4),'A':(10,7,4),'D':(10,6,-1),
        'L':(9,7,-1),'M':(9,6,-6)}


def mask(vs):
    return sum(1<<i for i in vs)


def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b


def add(adj,i,j):
    adj[i]^=1<<j
    adj[j]^=1<<i


@cache
def choices_of_sizes(n,k,lo=1):
    if not k:
        return ((),) if not n else ()
    return tuple((i,)+row for i in range(lo,n//k+1)
                 for row in choices_of_sizes(n-i,k-1,i))


@cache
def cycles(n,lo=4):
    if not n:
        return ((),)
    return tuple((i,)+row for i in range(lo,n+1) for row in cycles(n-i,i))


def types(p,g):
    for a,l in product(range(5-p-g),range(g+1)):
        yield 'C'+'A'*a+'D'*(4-p-g-a)+'L'*l+'M'*(g-l)+'P'*p


def generic_shapes(typ):
    groups=tuple(tuple(i for i,t in zip(GEN,typ) if t==c) for c in 'CADLMP')
    sym=tuple(tuple(i for group in groups for i in group)
              for groups in product(*(tuple(permutations(group)) for group in groups)))
    needs=tuple(LABELS[t][0]-LABELS[t][1] if t!='P' else None for t in typ)
    active=tuple(i for i,t in zip(GEN,typ) if t!='P')
    low=mask(i for i,t in zip(GEN,typ) if t in 'LM')
    for m in range(1<<len(EDGES)):
        links=tuple(EDGES[k] for k in bits(m))
        adj=[0]*14
        for i,j in links:
            add(adj,i,j)
        if adj[C]&low or any(adj[i]&adj[j] for i,j in links):
            continue
        gamma=tuple(adj[i].bit_count() for i in GEN)
        old=tuple(0 if n is None else n-g for n,g in zip(needs,gamma))
        if min(old)<0 or sum(old)>18 or sum(old)%2:
            continue
        equivalent=lambda s: tuple(sorted(tuple(sorted((s[i-C],s[j-C]))) for i,j in links))
        if any(equivalent(s)<links for s in sym):
            continue
        for cp in range(max(0,6-gamma[-1]),min(7,10-gamma[-1])+1) if 'P' in typ else (None,):
            c=tuple(LABELS[t][1] if t!='P' else cp for t in typ)
            b=tuple(LABELS[t][0] if t!='P' else gamma[j]+cp for j,t in enumerate(typ))
            d=tuple(8-x for x in c)
            old_delta=sum(k*x for k,x in zip(d,old))
            own_delta=sum(LABELS[typ[i-C]][2]+sum(min(4,d[j-C]) for j in bits(adj[i]))
                          for i in active)
            alpha=tuple(k-(len(active)==4 and bool(adj[i]&1<<GEN[-1]))
                        for i,k in zip(GEN,d))
            min_charge=18*(len(active)==4)+sum(a*x for a,x in zip(alpha,old))
            ex_cap=min((265-72-sum(c))//4-18,23+2*min(7,old[0]+2)-18)
            if old_delta>ex_cap or own_delta+min_charge>34:
                continue
            yield tuple(adj),old,c,b


@cache
def supports(typ,c,b):
    active=tuple(i for i,t in zip(GEN,typ) if t!='P')
    rows=[]
    two_stubs=set()
    for l in range(5):
        for gg in combinations(active,l):
            d=sum(8-c[i-C] for i in gg)
            raw=sum(b[i-C]-10 for i in gg)
            if d>4 or raw<0:
                continue
            two_stubs.update(combinations(gg,2))
            for xx in combinations(X,6-l):
                rows.append((mask(xx+gg),d,raw))
    return tuple(rows),frozenset(two_stubs)


def x_graphs(fixed,old,two_stubs):
    p=sum(old)//2
    allowed=tuple((i,j) for i,j in PAIRS if old[i-C] and old[j-C])
    single=tuple((i,j) for i,j in allowed if (i,j) in two_stubs and not (fixed[i]&1<<j))
    pair=tuple((i,j) for i,j in allowed if i!=j)

    def stubs(lens,ind,left,seen):
        if ind==len(lens):
            if not any(left):
                yield seen
            return
        options=single if lens[ind]==1 else pair if lens[ind]==2 else allowed
        for ij in options:
            if ind and lens[ind]==lens[ind-1] and ij<seen[-1]:
                continue
            i,j=(u-C for u in ij)
            if not left[i] or not left[j] or (i==j and left[i]<2):
                continue
            left[i]-=1
            left[j]-=1
            yield from stubs(lens,ind+1,left,seen+(ij,))
            left[i]+=1
            left[j]+=1

    for n in range(p,10):
        for cs in cycles(9-n):
            for lens in choices_of_sizes(n,p):
                for labels in stubs(lens,0,list(old),()):
                    adj=list(fixed)
                    first=0
                    for m,(l,r) in zip(lens,labels):
                        for v in range(first,first+m-1):
                            add(adj,v,v+1)
                        add(adj,first,l)
                        add(adj,first+m-1,r)
                        first+=m
                    for m in cs:
                        for v in range(m):
                            add(adj,first+v,first+(v+1)%m)
                        first+=m
                    yield tuple(adj)


def has_all_options(adj,rows):
    found=0
    for s,d,raw in rows:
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


EXPECTED={
    (0,2):(136,11102,0), (0,3):(64,3971,0), (0,4):(12,538,0),
    (1,1):(0,0,0), (1,2):(67,4118,0), (1,3):(149,6298,0)
}


def check(p,g):
    counts=Counter()
    for typ in types(p,g):
        for bare,old,c,b in generic_shapes(typ):
            counts['shape']+=1
            rows,stubs=supports(typ,c,b)
            for adj in x_graphs(bare,old,stubs):
                counts['graph']+=1
                counts['local']+=has_all_options(adj,rows)
    actual=tuple(counts[k] for k in ('shape','graph','local'))
    assert actual==EXPECTED[p,g], ((p,g),actual)
    print((p,g),actual,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parameters',nargs='*',type=int)
    args=parser.parse_args()
    if not args.parameters:
        for p,g in EXPECTED:
            check(p,g)
    elif tuple(args.parameters) in EXPECTED:
        check(*args.parameters)
    else:
        parser.error('expected a pair (passive count, active grade-nine count)')
