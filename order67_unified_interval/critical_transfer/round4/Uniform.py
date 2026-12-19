"""Check the smallest d8 case with one incidence multiset per degree."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from functools import cache
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
pc=int.bit_count


def bits(q):
    while q:
        z=q & -q
        yield z.bit_length()-1
        q ^= z


def load(seeds,raw):
    for n,line in enumerate(open(seeds)):
        d,*a=map(int,line.split())
        G[n]=tuple(a[:d])
        h=a[d]
        cls[n]=tuple((h>>i)&1 for i in range(d))
        for i,g in enumerate(G[n]):
            lab[n,i]=10*pc(g)+pc(g&h)
    rows=defaultdict(set)
    for line in open(raw):
        m,n,f=map(int,line.split())
        if m==110 and not f:
            sig=tuple(sorted(100*cls[n][i]+lab[n,i] for i in range(len(G[n]))))
            rows[sig].add(n)
    return rows


G,cls,lab={},{},{}


def homogeneous(rows):
    # Directed incidences on like degrees must be even including multiplicity.
    for a,b in product(rows,repeat=2):
        if len(a)!=8 or len(b)!=9:
            continue
        if Counter(5*[x%100 for x in a if x>=100])!=Counter(20*[x for x in b if x<100]):
            continue
        if any(5*v%2 for v in Counter(x for x in a if x<100).values()):
            continue
        t=sum(x//10%10 for x in a)*5+sum(x//10%10 for x in b)*20
        if t%6 or t<6*111:
            continue
        yield a,b,t//6


@cache
def families(n,i):
    # Enumerate outside link colours, intersect legal spoke strings,
    # project to the common positions and drop empty families.
    g=G[n]
    order=list(bits(g[i]))+[j for j in range(len(g)) if j!=i and not g[i]>>j&1]
    d=len(order)
    p=pc(g[i])
    full=(1<<(1<<d))-1
    one=[sum(1<<m for m in range(1<<d) if m>>k&1) for k in range(d)]
    sets={full}
    for j,k in combinations(range(d),2):
        if g[order[j]]>>order[k]&1:
            sets={f&s for f in sets for s in (one[j]|one[k],full^(one[j]&one[k]))}
    for k in range(d-1,p-1,-1):
        sets={(f|(f>>(1<<k))) & ((1<<(1<<k))-1) for f in sets}
    minimal=[]
    for f in sorted(sets-{0}, key=pc):
        if not any(f&z==z for z in minimal):
            minimal.append(f)
    return tuple(minimal)


@cache
def blocks(n,i,m,j,perm):
    # A single identification of the common vertices for BOTH colours.
    p=len(perm)
    full=(1<<p)-1
    remap=[sum(1<<k for k,v in enumerate(perm) if y>>v&1) for y in range(1<<p)]
    for f in families(n,i):
        for g in families(m,j):
            if all(x&remap[y] and (x|remap[y])!=full for x in bits(f) for y in bits(g)):
                return True
    return False

def offers(pop,roles,n,i):
    a=len(G[n])-8
    b=cls[n][i]
    x=list(bits(G[n][i]))
    for m in pop[b]:
        for j,g in enumerate(G[m]):
            if cls[m][j]!=a or lab[n,i]!=lab[m,j]:
                continue
            y=list(bits(g))
            for perm in permutations(range(len(x))):
                if not all(cls[n][u]==cls[m][y[k]] for u,k in zip(x,perm)):
                    continue
                if not all((cls[n][u],a,lab[n,u],b,lab[m,y[k]]) in roles
                           for u,k in zip(x,perm)):
                    continue
                if blocks(n,i,m,j,perm):
                    return True
    return False


def check(rows):
    groups=list(homogeneous(rows))
    assert len(groups)==4
    print("seeds,T,min_33_42,max_33_33,matching_seeds8,matching_seeds9")
    for a,b,t in groups:
        assert a==(133,)*8 and b[:2]==(33,33) and t==120
        assert rows[a]=={232}
        pop=rows[a],rows[b]
        roles=set()
        for c in (0,1):
            for n in pop[c]:
                for i,g in enumerate(G[n]):
                    for j in bits(g):
                        roles.add((c,cls[n][i],lab[n,i],cls[n][j],lab[n,j]))
        passed=[sum(all(offers(pop,roles,n,i) for i in range(len(G[n]))) for n in p)
                for p in pop]
        lower=100
        upper=0
        for n in rows[b]:
            C=Counter()
            for i,j in combinations(range(9),2):
                if cls[n][i]*cls[n][j] and G[n][i]>>j&1:
                    C[tuple(sorted((lab[n,i],lab[n,j])))] += 1
            assert all(42 not in z or z==(33,42) for z in C)
            lower=min(lower,C[33,42])
            upper=max(upper,C[33,33])
        print(" ".join(map(str,sorted(rows[b]))),t,lower,upper,*passed,sep=",")
        if lower>2*upper:
            continue
        # Every edge of a light link must have two common light neighbours.
        assert rows[b]=={1380} and b==(33,33,133,133,133,133,142,142,142)
        g=G[232]
        reached=1
        while True:
            before=reached
            for i in bits(before):
                reached |= g[i]
            if reached==before:
                break
        assert pc(reached)==8
        # The second light neighbour is constant on this connected link,
        # giving two distinct vertices with identical open neighbourhoods.


if __name__=="__main__":
    check(load(*sys.argv[1:]))
