"""Exhaust the outer argument on a 112-vertex control. No cones or solver."""
from itertools import combinations, combinations_with_replacement
from functools import cache

if not __debug__:
    raise RuntimeError("enable assertions")


def bits(s):
    return sum(1 << v for v in s)


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def join(graph, x, y):
    assert x != y and not (graph[x] >> y & 1)
    graph[x] |= 1 << y
    graph[y] |= 1 << x


def remove(graph, x, y):
    assert graph[x] >> y & 1
    graph[x] ^= 1 << y
    graph[y] ^= 1 << x


def free(graph, mask):
    return all(not graph[x] & mask for x in indices(mask))


m, k = 34, 3
cap = m+k
# Y0 and Y1 are complete bipartite graphs with three points per shore.
# Each shore is prescribed by four matching edges, default shore 1 elsewhere.
# Class labels 32,33 are free. Targets have vertices 80..111.
U = [bits(range(i*m, (i+1)*m)) for i in (0,1)]
Y = [[bits(range(68+6*i+3*j, 71+6*i+3*j)) for j in (0,1)] for i in (0,1)]


def build():
    h = [0]*112
    for i in (0,1):
        for v in indices(Y[i][0]):
            for w in indices(Y[i][1]):
                join(h, v, w)
    for x in range(m):
        for y in range(m):
            if x != y:
                join(h, x, m+y)
    for t in range(0,32,2):
        join(h, 80+t, 81+t)
    for t in range(m):
        for i in (0,1):
            u = i*m+t
            if t < 32:
                join(h, u, 80+t)
            j = 1-i
            chosen = (t//8)%2 if t//16 == j else 1
            for v in indices(Y[j][chosen]):
                join(h, u, v)
    return h


def alpha(graph):
    """Include/exclude recurrence with exact component splitting."""
    @cache
    def go(s):
        if not s:
            return 0
        one = s & -s
        cc = one
        while one:
            following = 0
            for x in indices(one):
                following |= graph[x]
            one = following & (s ^ cc)
            cc |= one
        if cc != s:
            return go(cc) + go(s ^ cc)
        v = max(indices(s), key=lambda x: (s & graph[x]).bit_count())
        rest = s ^ (1 << v)
        return max(go(rest), 1+go(rest & ~graph[v]))
    return go((1 << len(graph))-1)


def attained(h):
    # Check the actual completed graphs, preserving both original rows.
    pair = [bits((t,m+t)) for t in (32,33)]
    cases = [
        ('old', [], [], []),
        ('pair', [], [], pair),
        ('two erasures', [(68,71),(74,77)], [], pair + [bits((68,71,74,77))]),
        ('one erasure two insertions', [(0,50)], [(80,71),(96,77)],
         pair + [bits((0,50)) | Y[0][0] | Y[1][0]]),
    ]
    for name, erase, insert, rows in cases:
        g = h.copy()
        for x,y in erase:
            remove(g,x,y)
        for x,y in insert:
            join(g,x,y)
        for r in rows:
            g.append(0)
            for v in indices(r):
                join(g, v, len(g)-1)
        assert all(free(g, row) for row in g)
        a = alpha(g)
        assert a == cap
        print(name, 'order, rank', len(g), a)


def check(h, deletion):
    """Check disjoint tops and nears directly, without the label charging rule."""
    g = h.copy()
    if deletion is not None:
        remove(g, *deletion)
    # Pairs without a retained common neighbour. Allow even reinsertion.
    holes = [0]*112
    for x,y in combinations(range(112),2):
        if not (g[x] >> y & 1) and not g[x] & g[y]:
            holes[x] |= 1 << y
            holes[y] |= 1 << x

    def vulnerable(s):
        assert free(g, s)
        return {(x,y) for x in indices(s) for y in indices(holes[x] & s) if x < y}

    # An intact K3,3 forces a class. If the other one lost an edge, all
    # contacts to its prescribed shores from the compulsory class survive.
    intact = []
    for i in (0,1):
        for shore in Y[i]:
            assert not vulnerable(U[i] | shore)
        intact.append(all(g[v] & Y[i][1] == Y[i][1] for v in indices(Y[i][0])))
    assert any(intact)
    for i in (0,1):
        if not intact[i]:
            assert all(any((g[v] & shore) == shore for shore in Y[i])
                       for v in indices(U[1-i]))

    # Enumerate all independent projections meeting both classes.
    assert all((U[1-i] & ~g[x]).bit_count() <= 2 for i in (0,1) for x in indices(U[i]))
    projections = []
    for num in (1,2):
        for left in combinations(indices(U[0]), num):
            right = U[1]
            for x in left:
                right &= ~g[x]
            part = right
            while part:
                projections.append(bits(left) | part)
                part = (part-1) & right
    assert len(projections) == len(set(projections))

    # Fixed witness family. Take any class minus one plus either shore,
    # with or without the missing label's target.
    nears, tops = [], []
    for i in (0,1):
        for t in range(m):
            for shore in Y[i]:
                near = (U[i] ^ (1 << (i*m+t))) | shore
                assert near.bit_count() == cap-1 and not vulnerable(near)
                nears.append(near)
                if t < 32:
                    top = near | (1 << (80+t))
                    assert top.bit_count() == cap
                    tops.append((top, vulnerable(top)))

    survivors = []
    for r in projections:
        # Every completion with this projection avoids all of forbidden.
        forbidden = (U[0] | U[1]) ^ r
        for v in indices(r):
            forbidden |= g[v]
        assert not r & forbidden
        dangers = [a for t,a in tops if not t & ~forbidden]
        if dangers:
            if deletion is None:
                # Unlimited insertions. A single immutable missed top suffices.
                if any(not a for a in dangers):
                    continue
            elif not set.intersection(*dangers):
                # No single insertion can spoil every missed top.
                continue
        survivors.append((r, forbidden))
    tested = 0
    for triple in combinations_with_replacement(survivors, 3):
        tested += 1
        # An intersection precludes the only edge that could save the common near.
        assert any(p & q and any(not s & ~(a & b) for s in nears)
                   for (p,a),(q,b) in combinations(triple,2))
    return len(projections), len(survivors), tested


if __name__ == '__main__':
    graph = build()
    attained(graph)
    print('no erasure, unlimited insertions: projections, remaining, triples', *check(graph, None))
    checks = [check(graph, (x,y)) for x,y in combinations(range(112), 2) if graph[x] >> y & 1]
    print('one erasure and at most one insertion: erasures, projections, remaining, triples',
          len(checks), *(sum(line) for line in zip(*checks)))
