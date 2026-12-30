"""Common replay for the optional-label threshold examples."""
from functools import cache
from itertools import combinations
from math import prod
from adaptive import (F, groups, lists, mask, members, independent, edge, safe,
                      price, audit, block, covers, subsets, join, Y, L)


def cyclic_maxima(graph, threshold, target):
    """Enumerate through vertex zero, then close under verified rotations."""
    n = len(graph)
    domain = (1<<n)-1

    def rotate(m):
        return ((m<<1) & domain) | (m>>(n-1))

    assert all(rotate(row) == graph[(i+1)%n] for i,row in enumerate(graph))
    bare = [sum(1<<j for j in members(row) if not row & graph[j]) for row in graph]
    best = set()

    def extend(chosen, pool, need):
        if not need:
            # Every point left in the pool would extend this safe set.
            assert not pool
            best.add(chosen)
            return
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length()-1
            rest = pool & ~bare[i]
            for j in members(graph[i] & chosen):
                rest &= ~(graph[i] & graph[j])
            extend(chosen | bit, rest, need-1)

    extend(1,domain & ~1 & ~bare[0],target-1)
    assert best
    for m in list(best):
        for _ in range(n-1):
            m = rotate(m)
            best.add(m)
    best = sorted(best)
    assert all(m.bit_count() == target and safe(graph,domain,m) for m in best)
    # For each point record which maximizers avoid it.
    avoid = [sum(1<<j for j,m in enumerate(best) if not (m>>i)&1) for i in range(n)]
    assert 2 <= threshold <= n
    for drop in combinations(range(1,n),threshold-2):
        options = avoid[0]
        for i in drop:
            options &= avoid[i]
        assert options

    def independent_drops(pool, options):
        assert options
        while pool:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length()-1
            independent_drops(pool & ~graph[i], options & avoid[i])

    independent_drops(domain & ~1 & ~graph[0],avoid[0])
    return target,best


@cache
def local_maxima(graph, threshold, target):
    """Exact local test, keyed by the full ordered adjacency matrix."""
    n = len(graph)
    domain = (1<<n)-1
    if n > 22:
        return cyclic_maxima(graph,threshold,target)
    sets = [0]
    for i in range(n):
        # Safety is hereditary with marks fixed on the whole domain.
        sets += [m | (1<<i) for m in sets if safe(graph,domain,m | (1<<i))]
    k = max(map(int.bit_count,sets))
    best = [m for m in sets if m.bit_count() == k]
    # Every smaller subset extends to one of this size. Independent
    # sets of any size are among the safe sets already enumerated.
    assert threshold <= n
    for drop in combinations(range(n), threshold-1):
        forbidden = mask(*drop)
        assert any(not m & forbidden for m in best)
    for forbidden in sets:
        if independent(graph,forbidden):
            assert any(not m & forbidden for m in best)
    return k,best


def verify(threshold, first, shores, second):
    """Block specifications give order, cyclic steps, safe cap and number attaining it."""
    g = [0]*16
    hub,p = mask(6),mask(15)

    def new(n):
        start = len(g)
        g.extend([0]*n)
        return mask(*range(start,start+n))

    A,B1,B2,H0,Q,z = map(new,(2,7,7,6,4,1))
    B,H = B1|B2,H0|p
    for i in range(6):
        edge(g,i,(i+1)%6)
    for m,t in [(hub,63),(Y,mask(2,3,4)),(L,mask(3,4,5)),(p,mask(1,3,4)),
                (A,mask(1,2)),(B,mask(0,5)),(H0,mask(3,4)),(Q,mask(0,1,2,5)),
                (A|Y|L|z,B),(H0,Q)]:
        join(m,t,g)

    attached = []
    centred = []

    def circulant(spec, centre=None):
        size,steps,_,_ = spec
        M = new(size) if centre is None else mask(centre) | new(size-1)
        vertices = list(members(M))
        for i,x in enumerate(vertices):
            for k in steps:
                edge(g,x,vertices[(i+k)%size])
        return M,vertices

    def attach(tops,left,right):
        M,vertices = circulant(first)
        c,d = (mask(*(vertices[i] for i in side)) for side in shores)
        assert not c & d and independent(g,c) and independent(g,d)
        assert (c|d).bit_count() == threshold
        join(tops,c|d,g)
        join(left,c,g)
        join(right,d,g)
        attached.append(M)
        return c,d

    ca,da = attach(hub,mask(2),mask(4))
    cl = dl = 0
    for _ in range(5):
        ci,di = attach(L|z,B1,B2)
        cl |= ci
        dl |= di

    n = len(g)
    Z,Zp = new(11),new(11)
    a,b,c,d = block(n,Y|hub,Q,g)
    e,f,h,j = block(n+11,L,A,g)
    for i in members(Z|Zp):
        M,_ = circulant(second,i)
        centred.append(M)

    C = 24 + 6*first[2] + 22*second[2]
    V = (1<<len(g))-1
    D = V ^ 32767
    base = [sum(m for m,t in zip((A,B,H,Q),groups) if t>>s&1) for s in range(15)]
    small = base.copy()
    for s,m in [(6,ca),(0,da),(3,da)]:
        small[s] |= m
    assert set.intersection(*map(set,lists)) == {6}
    assert sum((r & ~m).bit_count() for r,m in zip(small,base)) == threshold + da.bit_count()
    U = small.copy()
    for s,m in [(6,a),(3,b),(0,c|e|cl),(1,d),(7,d),(12,f|dl),(14,h)]:
        U[s] |= m

    def output(rows):
        out = [r & D if D>>s&1 else F[s] | rows[s] for s,r in enumerate(g)]
        for s,m in enumerate(rows):
            assert not (m & ~D or base[s] & ~m)
            assert independent(g,m) and independent(F,F[s])
            assert all(not rows[t] & m for t in members(F[s]))
            for v in members(m):
                out[v] |= mask(s)
        assert audit(out,V) == audit(g,D)
        return out

    def family():
        pieces = attached+centred
        union = B|H
        choices = []
        for M in pieces:
            assert not M & union
            union |= M
            _,_,k,count = first if M in attached else second
            # Check intrinsic and ambient marks coincide inside this block.
            for v in members(M):
                for w in members(M & g[v]):
                    assert bool(g[v] & g[w]) == bool(g[v] & g[w] & M) == (M in attached)
            vertices = list(members(M))
            graph = tuple(mask(*(i for i,v in enumerate(vertices) if g[u] & mask(v)))
                          for u in vertices)
            maximum,local = local_maxima(graph,threshold,k)
            assert maximum == k and len(local) == count
            best = [mask(*(vertices[i] for i in members(m))) for m in local]
            if M in attached:
                assert all(t & (ca|da|cl|dl) for t in best)
            choices.append(best)
        assert union == D & ~(A|Q|z)
        # Each ambient bare pair in the union must be internal. No edge
        # can lose its last mark on D. All triangles are internal too.
        for x,y in combinations(members(union),2):
            if not g[x] & mask(y):
                continue
            tips = g[x] & g[y]
            if tips:
                assert tips & D
            else:
                assert any(M & mask(x) and M & mask(y) for M in pieces)
            for v in members(tips & union):
                assert any(mask(x,y,v) & ~M == 0 for M in pieces)
        E = B | H | sum(next(t for t in best if not t & (dl|Z|Zp)) for best in choices)
        assert E.bit_count() == C-3 and safe(g,D,E) and safe(g,V,E|mask(2,3,5))
        print("traces",prod(map(len,choices)),"size",E.bit_count())
        return E

    def exclusion():
        for I in lists:
            for s in I:
                assert F[s] & groups[1] and F[s] & groups[2]
        assert all(g[v] & Z == Z for v in members(Y|hub|Q))
        assert all(g[v] & Zp == Zp for v in members(L|A))
        for M,I,t in [(Z,lists[2],groups[3]),(Zp,lists[1],groups[0])]:
            assert sum(bool(mask(s)&t) for s in I) == 2
            rows = [0]+[m for m in subsets(M) if independent(g,m)]
            assert all(not independent(g,M & ~(r|s)) for r in rows for s in rows)

    before = audit(g,V)
    i = price(g,0,1,(mask(5),mask(2,15)))
    j = price(g,2,3,(mask(1),mask(4)))
    k = price(g,4,5,(mask(3),mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert V ^ (j|k) == D and D & i == Q | p
    R = D & ~i
    assert D & g[0] & g[1] == Q and D & g[3] & g[4] == H
    assert g[1] & R == A == g[1] & g[2] & R
    assert g[0] & R == B == g[0] & g[5] & R
    assert covers(63,[B|Q,A|H|Q,0,0,H,0],g,V,D)
    for left,right in [(A|Y,B),(Q,H0),(p,mask(1))]:
        for x in members(left):
            for y in members(right):
                assert g[x] & mask(y) and not g[x] & g[y]
    E = family()
    exclusion()
    initial,limited,final = map(output,(base,small,U))
    exceptional = []
    for m in [0,*subsets(32767)]:
        if independent(F,m):
            aa,bb,hh,qq = (bool(m&t) for t in groups[:4])
            if m.bit_count() > 3+hh+(hh and qq and aa)+(qq and bb):
                exceptional.append(tuple(members(m)))
    assert sorted(exceptional) == lists
    for I,top in zip(lists,[6,6,11,6]):
        K = 0
        for s in I:
            K |= U[s]
        P = mask(0,2,4,top)
        assert covers(P,[K]*15,g,V,D)
        assert safe(initial,V,E|mask(*I))
        print(I,"->",tuple(members(P)))
    assert all(safe(out,V,E|mask(12,13,14)) for out in (limited,final))
    after = audit(final,V)
    assert after < before
    print("order",len(g),"prices 10 9 9 caps",C,C+1,C,"marks",before,after)
    print("minimum optional labels",threshold)
