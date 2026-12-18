"""Local mixed-edge price proof. Adapted from triangleNine.py and fixedLight.py
and caps.py, endpoint44.py in project checkpoint 0fe85737e8555ef74c1e8718314fb8f8fdbcd1bc.
"""
from collections import Counter,defaultdict
from pathlib import Path
from itertools import permutations,combinations
from functools import lru_cache
import subprocess,tempfile

def links():
    assert __debug__
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'ten'
        subprocess.run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('TenLinks.cpp')),'-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)]).splitlines()
    out=[]
    for line in lines:
        m=tuple(map(int,line.split()))
        G=[set(bits(b)) for b in m]
        assert all(2<=len(x)<=len(G)-4 for x in G)
        assert sum(map(len,G))>=20
        out.append(G)
    assert Counter(map(len,out))=={8:7,9:61,10:882}
    return out

def minimal(masks):
    result = []
    for m in sorted(masks, key=int.bit_count):
        if m and not any(z & m == z for z in result):
            result.append(m)
    return tuple(result)


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def projections(g, x, y):
    # Link at a triangle corner with the other two positions x,y.
    # First the neighbours of x, then those of y, omitting x and y.
    assert y in g[x] and not g[x] & g[y]
    order = sorted(g[x] - {y}) + sorted(g[y] - {x})
    k = len(order)
    order += sorted(set(range(len(g))) - set(order) - {x, y})
    n = len(order)
    assert n == len(g) - 2
    all_spokes = (1 << (1 << n)) - 1
    ones = [sum(1 << j for j in range(1 << n) if j >> i & 1) for i in range(n)]
    possible = {all_spokes}
    for i in range(n):
        for j in range(i):
            if order[i] in g[order[j]]:
                cond = ones[i] | ones[j], all_spokes ^ (ones[i] & ones[j])
                possible = {m & p for m in possible for p in cond}
    # Project each family separately onto the first k spokes.
    for i in reversed(range(k, n)):
        possible = {(m | (m >> (1 << i))) & ((1 << (1 << i)) - 1) for m in possible}
    return minimal(possible)


@lru_cache(None)
def light(a, b):
    # All identifications, independently on the two disjoint groups.
    choices = set()
    for g in L[:7]:
        assert len(g) == 8
        for x, N in enumerate(g):
            for y in N:
                if (len(N) - 1, len(g[y]) - 1) != (a, b):
                    continue
                F = projections(g, x, y)
                for p in permutations(range(a)):
                    for q in permutations(range(a, a + b)):
                        perm = [1 << sum(1 << t for j, t in enumerate(p + q) if w >> j & 1)
                                for w in range(1 << (a + b))]
                        choices.update(sum(perm[w] for w in bits(m)) for m in F)
    return minimal(choices)


def allowed(x, y, k):
    # Bit i says this triangle edge can take colour i.
    return int(x | y == (1 << k) - 1) + 2 * int(x & y == 0)


@lru_cache(None)
def forbidden(f, g, a, b, c):
    # Common groups are A on vx, B on xy and C on vy.
    # Spoke strings at v,x,y are on AC, AB and BC respectively.
    bad = (1 << (1 << (b + c))) - 1
    for v in bits(f):
        for x in bits(g):
            vx = allowed(v & ((1 << a) - 1), x & ((1 << a) - 1), a)
            if not vx:
                continue
            for y in bits(bad):
                xy = allowed(x >> a, y & ((1 << b) - 1), b)
                vy = allowed(v >> a, y >> b, c)
                if xy and vy and vx | xy | vy == 3:
                    bad ^= 1 << y
            if not bad:
                return 0
    return bad


def impossible(g, x, y):
    a, c = len(g[x]) - 1, len(g[y]) - 1
    root = projections(g, x, y)
    # The 8-8 edge xy has codegree two or three.
    for b in (1, 2):
        for f in root:
            for h in light(a, b):
                z = forbidden(f, h, a, b, c)
                if z and any(m & z == m for m in light(b, c)):
                    return False
    return True


@lru_cache(None)
def projected(a, b):
    """Families of outside spokes at a light vertex, retaining each possible witness."""
    choices = set()
    for g in L[:7]:
        for v, N in enumerate(g):
            for y in N:
                if (len(N) - 1, len(g[y]) - 1) != (a, b):
                    continue
                order = sorted(N - {y}) + sorted(g[y] - {v})
                order += sorted(set(range(8)) - set(order) - {v, y})
                assert len(order) == 6
                all_spokes = (1 << 64) - 1
                ones = [sum(1 << j for j in range(64) if j >> i & 1) for i in range(6)]
                possible = {all_spokes}
                for i in range(6):
                    for j in range(i):
                        if order[i] in g[order[j]]:
                            cond = ones[i] | ones[j], all_spokes ^ (ones[i] & ones[j])
                            possible = {m & p for m in possible for p in cond}
                for i in reversed(range(a + b, 6)):
                    possible = {(m | (m >> (1 << i))) & ((1 << (1 << i)) - 1) for m in possible}
                assert set(minimal(possible)) == set(projections(g, v, y))
                for p in permutations(range(a)):
                    for q in permutations(range(a, a + b)):
                        perm = [1 << sum(1 << t for j, t in enumerate(p + q) if w >> j & 1)
                                for w in range(1 << (a + b))]
                        choices.update(sum(perm[w] for w in bits(m)) for m in possible)
    # For each designated string retain minimal families containing it.
    return set().union(*(minimal(f for f in choices if f >> x & 1) for x in range(1 << (a + b))))


@lru_cache(None)
def options(a, c):
    """Each mask is a set of patterns on xy, xA, yC, in that bit order."""
    result = set()
    for b in (1, 2):
        for f in projected(a, b):
            for g in projected(c, b):
                z = 0
                for x in bits(f):
                    for y in bits(g):
                        p = (x % (1 << a)) | ((y % (1 << c)) << a)
                        z |= allowed(x >> a, y >> c, b) << (2 * p)
                if z:
                    result.add(z)
    return sorted(result)


@lru_cache(None)
def index(a, c):
    masks = options(a, c)
    rows = [0] * (2 << (a + c))
    for k, mask in enumerate(masks):
        for j in bits(mask):
            rows[j] |= 1 << k
    return (1 << len(masks)) - 1, rows


@lru_cache(None)
def supported(a, c, present):
    # Retain precisely the union of the option masks contained in present.
    keep, rows = index(a, c)
    for w in bits(((1 << len(rows)) - 1) ^ present):
        keep &= ~rows[w]
        if not keep:
            return 0
    return sum(1 << j for j in bits(present) if rows[j] & keep)


def blocked(g):
    """All colourings of the link g with no legal assignment to its spokes."""
    n = len(g)
    all_spokes = (1 << (1 << n)) - 1
    ones = [sum(1 << m for m in range(1 << n) if m >> i & 1) for i in range(n)]
    edges = [(i, j) for i, N in enumerate(g) for j in sorted(N) if i < j]
    cond = [(ones[i] | ones[j], all_spokes ^ (ones[i] & ones[j])) for i, j in edges]

    def visit(k, possible, word):
        if k == len(cond):
            if not possible:
                yield word
        else:
            for colour, mask in enumerate(cond[k]):
                yield from visit(k + 1, possible & mask, word | (colour << k))

    return edges, list(visit(0, all_spokes, 0))


def pair_blocks(g, edges, base, x, y):
    """Group colourings equal on all link edges outside the two stars."""
    A, C = sorted(g[x] - {y}), sorted(g[y] - {x})
    positions = [edges.index((x, y))]
    positions += [edges.index(tuple(sorted((x, z)))) for z in A]
    positions += [edges.index(tuple(sorted((y, z)))) for z in C]
    mask = sum(1 << j for j in positions)
    groups = defaultdict(list)
    for m in base:
        shift = sum(1 << k for k, j in enumerate(positions) if m >> j & 1)
        groups[m & ~mask].append((m, 1 << shift))
    return len(A), len(C), tuple(groups.values())


def sieve(remaining, a, c, blocks):
    for block in blocks:
        present = sum(z for w, z in block if w in remaining)
        if not present:
            continue
        keep = supported(a, c, present)
        if keep != present:
            for w, z in block:
                if not z & keep:
                    remaining.discard(w)



PRICE=[(),(),(70,77,44),(210,170,142,108),(276,254,232,194,144)]

def families(a, x, k0):
    # Spokes at one end of the deleted pair. First k0 positions are shared.
    order = list(a[x]) + sorted(set(range(len(a))) - a[x] - {x})
    n = len(order)
    allm = (1 << (1 << n)) - 1
    bits = [sum(1 << m for m in range(1 << n) if m >> i & 1) for i in range(n)]
    choices = [
        (allm ^ (bits[i] & bits[j]), bits[i] | bits[j])
        for i in range(n)
        for j in range(i)
        if order[i] in a[order[j]]
    ]
    masks = {allm}
    for p, q in choices:
        masks = {m & r for m in masks for r in (p, q)}
    for k in reversed(range(k0, n)):
        masks = {(m | (m >> (1 << k))) & ((1 << (1 << k)) - 1) for m in masks}
    minimal = []
    for m in sorted(masks, key=int.bit_count):
        if not any(m & z == z for z in minimal):
            minimal.append(m)
    return minimal


def obstruction(k,left,right):
    # The two families would have to force a common 0 and a common 1.
    n=1<<k
    assert left and right
    if 0 in left or 0 in right:return True
    masks=[sum(1<<j for j in range(n) if i&j and (i|j)!=n-1) for i in range(n)]
    def bad(f):
        b=(1<<n)-1
        while f and b:
            b&=masks[(f&-f).bit_length()-1]
            f&=f-1
        return b
    need=min(map(int.bit_count,right))
    badsets={bad(f) for f in left if bad(f).bit_count()>=need}
    for p in permutations(range(k)):
        perm=[1<<sum(1<<p[j] for j in range(k) if i>>j&1) for i in range(n)]
        for b in badsets:
            c=sum(x for j,x in enumerate(perm) if b>>j&1)
            if any(c&f==f for f in right):return True
    return False

def allroot(A,k):
    return {f for a in A for i,h in enumerate(a) if len(h)==k for f in families(a,i,k)}

def small_links():
    # Check just the patterns exceeding the 05 prices.
    opposite=allroot(L[:7],4)
    counts=Counter()
    for g in L[:68]:
        n=len(g)
        t=sum(map(len,g))//2
        cases=[]
        for mask in range(1<<n):
            m=set(bits(mask))
            if any((len(N)>4 or n==8 and (len(N)>3 or len(N-m)>1)) and x not in m
                   for x,N in enumerate(g)):continue
            price=sum(PRICE[len(N)][len(m&N)] for j,N in enumerate(g) if (j in m)==(n==8))
            if (104*t-price>488 if n==8 else 104*t+price>2168):cases.append(m)
        if not cases:continue
        counts[n,'start']+=len(cases)
        for x,N in enumerate(g):
            for y in N:
                if y<=x or not any(x not in m and y not in m for m in cases):continue
                if impossible(g,x,y):
                    cases=[m for m in cases if x in m or y in m]
        if not cases:continue
        counts[n,'triangle']+=len(cases)
        edges,base=blocked(g)
        groups={(x,y):pair_blocks(g,edges,base,x,y) for x,y in edges}
        for m in cases:
            D=set(base)
            while D:
                old=len(D)
                for x,y in edges:
                    if not {x,y}&m:sieve(D,*groups[x,y])
                if old==len(D):break
            if D:
                counts[n,'blocked']+=1
                assert any(x not in m and len(N)==4 and
                           not obstruction(4,set(families(g,x,4)),opposite)
                           for x,N in enumerate(g))
    print('Eight and nine patterns',dict(counts))
    assert (counts[8,'start'],counts[8,'triangle'],counts[8,'blocked'])==(93,6,0)
    assert (counts[9,'start'],counts[9,'triangle'],counts[9,'blocked'])==(7654,305,4)
    print('All eliminated by pair recolouring or the endpoint test.')

def near(L,limit=48):
    data=[]
    opp=allroot(L[:7],4)
    for i,g in enumerate(L[:68]):
        n=len(g)
        t=sum(map(len,g))//2
        cases=[]
        cap=488+1680*(n-8)
        for mask in range(1<<n):
            m=set(bits(mask))
            if any((len(N)>4 or n==8 and (len(N)>3 or len(N-m)>1)) and x not in m
                   for x,N in enumerate(g)):continue
            price=sum(PRICE[len(N)][len(m&N)] for j,N in enumerate(g) if (j in m)==(n==8))
            slack=cap-104*t+(price if n==8 else -price)
            if 0<=slack<=limit:
                cases.append((m,slack))
        if not cases:continue
        for x,N in enumerate(g):
            for y in N:
                if y<=x or not any(x not in m and y not in m for m,z in cases):continue
                if impossible(g,x,y):
                    cases=[(m,z) for m,z in cases if x in m or y in m]
        if not cases:continue
        edges,base=blocked(g)
        groups={(x,y):pair_blocks(g,edges,base,x,y) for x,y in edges}
        for m,z in cases:
            D=set(base)
            while D:
                old=len(D)
                for x,y in edges:
                    if not {x,y}&m:sieve(D,*groups[x,y])
                if old==len(D):break
            if D:
                if any(x not in m and len(N)==4 and not obstruction(4,set(families(g,x,4)),opp) for x,N in enumerate(g)):continue
                labels=tuple(sorted((int(x in m),len(N),len(N&m)) for x,N in enumerate(g)))
                data.append((n,i,z,labels))
    return data

def tighten(data,lim):
    while True:
        cost=defaultdict(lambda:lim+1)
        for n,i,z,labels in data:
            for d,p,j in labels:
                key=(n,8+d,p,j)
                cost[key]=min(cost[key],z)
        new=[r for r in data if r[2]+sum(cost[(8+d,r[0],p,j)] for d,p,j in r[3])<=lim]
        if new==data:return new
        data=new

def sums(data,k,lim):
    entries=sorted(set((z,sum(256**(p*(p+1)//2-3+j) for d,p,j in labels if 8+d!=k),
                     tuple((p,j)for d,p,j in labels if 8+d==k)) for n,i,z,labels in data if n==k))
    print(k,"signatures",len(entries))
    out=defaultdict(list)
    def rec(i,h,z,u,A,Z=()):
        if not h:
            if any(v%2 for v in A.values()):return
            if sum((j if k==9 else p-j)*v for (p,j),v in A.items())%6:return
            out[z,u].append(Z)
            return
        for j in range(i,len(entries)):
            delta,v,B=entries[j]
            if z+delta>lim:break
            rec(j,h-1,z+delta,u+v,A+Counter(B),Z+(j,))
    rec(0,lim//4,0,0,Counter())
    print(k,"totals",len(out))
    return out,entries

def compatible(G,labels):
    # labels[x] contains all directed incidences (other degree, p, j).
    n=len(labels)
    def support(x,y,p,j):
        for k,need in [(8,p-j),(9,j)]:
            if not need:continue
            def options(i,r):
                # The third vertex has degree k and has to see r too.
                return [(a,b) for h,a,b in labels[i]
                        if h==k and (b if r==9 else a-b)>0]
            A=options(x,G[y])
            B=options(y,G[x])
            def fits(z,a,b):
                u=(G[x],*a)
                v=(G[y],*b)
                return u in labels[z] and v in labels[z] and (u!=v or labels[z].count(u)>=2)
            Z=[i for i in range(n) if i!=x and i!=y and G[i]==k]
            if sum(any(fits(z,a,b) for a in A for b in B) for z in Z)<need:return False
            if sum(any(fits(z,a,b) for b in B for z in Z) for a in A)<need:return False
            if sum(any(fits(z,a,b) for a in A for z in Z) for b in B)<need:return False
        return True
    for x in range(n):
        for (k,p,j),multiplicity in Counter(labels[x]).items():
            if sum(support(x,y,p,j) for y in range(n) if y!=x and G[y]==k and
                   (G[x],p,j) in labels[y])<multiplicity:
                return False
    return True

def unpack(k,e):
    _,v,own=e
    return [(17-k,p,b) for p in range(2,5) for b in range(p+1)
            for _ in range(v//(256**(p*(p+1)//2-3+b))%256)]+[(k,*q) for q in own]

def boundary(T):
    lim=2*T
    data=near(L,lim)
    n=len(data)
    data=tighten(data,lim)
    print("order",T,n,"to",len(data))
    A,LA=sums(data,8,lim)
    B,LB=sums(data,9,lim)
    matches=set(A)&{(lim-z,u)for z,u in B}
    total=sum(len(A[z,w])*len(B[lim-z,w])for z,w in matches)
    print("matched totals",len(matches),"paired multisets",total)
    assert total=={24:0,28:0,32:6,36:9}[T]
    for z,w in sorted(matches):
        for v in A[z,w]:
            for u in B[lim-z,w]:
                G=[8]*len(v)+[9]*len(u)
                labels=[unpack(8,LA[i]) for i in v]+[unpack(9,LB[i]) for i in u]
                assert list(map(len,labels))==G
                assert not compatible(G,labels),(T,v,u)
    print("None compatible at",T)

def check():
    global L
    L=links()
    assert all(len(g)==8 for g in L[:7])
    small_links()
    original,remain=Counter(),Counter()
    for g in L:
        if len(g)!=10:continue
        t=sum(map(len,g))//2
        must={i for i,N in enumerate(g) if len(N)>4}
        assert t<=20
        cases=[]
        for h in range(11):
            if 104*t+276*(10-h)<3776:continue
            for xs in combinations(range(10),h):
                m=set(xs)
                if not must<=m:continue
                z=104*t+sum(PRICE[len(N)][len(m&N)] for i,N in enumerate(g) if i not in m)
                if z>=3776:
                    original[t]+=1
                    cases.append(m)
        if not cases:continue
        for i,N in enumerate(g):
            for j in N:
                if j<=i or not any(i not in m and j not in m for m in cases):continue
                if impossible(g,i,j):
                    cases=[m for m in cases if i in m or j in m]
        if not cases:continue
        remain[t]+=len(cases)
        if t==20:
            # Every surviving marking contains a light vertex with a pair
            # of light twins as neighbours in this five-cycle blow-up.
            pairs={frozenset(N) for N in g}
            assert len(pairs)==5 and all(sum(N==p for N in g)==2 for p in pairs)
            assert all(len(N)==4 for N in g)
            assert all(any(x not in m and any(len({y for y in N if y not in m and g[y]==p})==2
                                    for p in pairs) for x,N in enumerate(g)) for m in cases)
            i,j=next((a,b) for a,b in combinations(g[0],2) if g[a]==g[b])
            cases=[set(range(10))-{0,i,j}]
        edges,base=blocked(g)
        for m in cases:
            D=set(base)
            for z in range(3):
                last=len(D)
                for x,y in edges:
                    if x in m or y in m:continue
                    sieve(D,*pair_blocks(g,edges,D,x,y))
                    if not D:break
                if len(D)==last or not D:break
            assert not D,(g,t,m,len(D))
    print('At least 3776 by number of triangles',dict(original))
    print('After the triangle test',dict(remain))
    assert sum(original.values())==914 and remain=={16:1,19:1,20:156}
    print('All eliminated by pair recolouring.')
    for k in (11,12,13):
        t=max(j+2*(k-j)+(k-j)**2//4 for j in range(5,k+1,2))
        # With all positions light the degree sum gives t <= 2k.
        assert max(104*t+276*(k-1)-44,104*t+276*(k-2),104*2*k+276*k)<488+1680*(k-8)-72
    assert 3848==488+1680*(10-8)
    assert 2168==488+1680*(9-8)
    assert 3*104*4-488==760 and 1680-3*104//2==1524
    print('Verified 760T <= 1524E.')
    for T in (24,28,32,36):boundary(T)
    print("Verified 2E > T for 24 through 37.")
if __name__=='__main__':check()
