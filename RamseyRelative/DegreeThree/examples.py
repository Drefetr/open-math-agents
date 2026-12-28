"""Actual labelled checks for the simultaneous obstruction of Examples.md."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import graph, simple_tf, vertices


def mask(ids):
    return sum(1 << i for i in ids)


def free(h, subset):
    return all(not h[j] & subset for j in vertices(subset))


def verify(r):
    n = 7 + 6*r
    c = 3*r+4
    P = [list(range(7+i*r,7+(i+1)*r)) for i in range(3)]
    D = [list(range(7+(i+3)*r,7+(i+4)*r)) for i in range(3)]
    X,Y = [1,2,3],[4,5,6]
    red = [(0,x) for x in X]
    blue = [(0,y) for y in Y]
    bare = []
    triangles = {(0,x,y) for x,y in product(X,Y)}
    for i in range(3):
        for j in range(3):
            (red if i!=j else blue).append((X[i],Y[j]))
        m = (i+1)%3
        red.extend(product((X[i],Y[i]),P[i]))
        blue.extend(product((X[m],Y[i]),D[i]))
        triangles.update((X[i],Y[i],p) for p in P[i])
        triangles.update((X[m],Y[i],p) for p in D[i])
        bare.extend(product(P[i],D[m]))
    g = graph(n,red+blue+bare)
    lone = graph(n,bare)
    sides = [graph(n,red+bare),graph(n,blue+bare)]
    assert all(simple_tf(h) for h in sides)
    assert all(a&b == z and a|b == y for a,b,z,y in zip(*sides,lone,g))
    assert {(x,y,z) for x,y,z in combinations(range(n),3)
            if g[x] >> y & 1 and g[x] >> z & 1 and g[y] >> z & 1} == triangles
    assert all(not g[x] & g[y] & g[z] for x,y,z in triangles)
    assert all(bool(lone[x]>>y&1) == (g[x]&g[y] == 0)
               for x in range(n) for y in vertices(g[x]))

    # Equal open neighbourhoods in each group and common survival
    # in every restriction allow extending any nonempty partial choice
    # to the whole group. The same argument applies to safety.
    for h in [g,lone]+sides:
        for part in P+D:
            assert len({h[x] for x in part})==1
    blocks = [1<<i for i in range(7)] + [mask(ids) for ids in P+D]
    choices = [sum(blocks[i] for i in vertices(s)) for s in range(1 << len(blocks))]
    ts = [mask(t) for t in triangles]
    assert max(s.bit_count() for s in choices if free(lone,s)
               and all(s&t != t for t in ts)) == c
    failures = 0
    L,R = list(range(n,n+3)),list(range(n+3,n+6))
    extra = list(product(L,R))
    for i in range(3):
        extra += [(L[i],X[i]),(R[i],Y[i])]
        for j in range(3):
            if i!=j:
                extra.extend(product([L[i]],P[j]))
                extra.extend(product([R[i]],D[j]))
    completed = graph(n+6,red+blue+bare+extra)
    assert all(not completed[a] & completed[b] for a,b in extra)
    assert all(completed[a] >> b & 1 or completed[a] & completed[b]
               for a,b in combinations(range(n+6),2))
    for i,h in enumerate(sides):
        assert h[0] == mask((X,Y)[i])
        t = ((1<<n)-1) ^ (1|h[0])
        if r>=4:
            assert min(x.bit_count() for x in h[1:])>=4
            assert min((h[j]&t).bit_count() for j in vertices(t))>=4
        sets = [s for s in choices if free(h,s)]
        assert max(s.bit_count() for s in sets)==c
        assert all(s&1 for s in sets if s.bit_count()==c)
        best = max(s.bit_count() for s in sets if not s&~t)
        assert best == c-1
        maxima = [s for s in sets if not s&~t and s.bit_count()==best]
        assert maxima == [mask((Y,X)[i])+sum(mask(part) for part in (D,P)[i])]
        A = {z:h[z]&t for z in vertices(h[0])}
        candidates = [A[x]|A[y] for x,y in combinations(A,2)]
        candidates += [A[z]|(g[0]&g[z]&t) for z in A if g[0]&g[z]]
        assert len(set(candidates))==6
        # Both helper shores give at most three extra vertices.
        # The side-specific shore attains this bound at both old ranks.
        k = graph(n+6,(red,blue)[i]+bare+extra)
        assert simple_tf(k)
        big = maxima[0] | mask((L,R)[i])
        assert big.bit_count()==c+2 and free(k,big|1)
        rest = ((1<<(n+6))-1) ^ (1|k[0])
        newA = {z:k[z]&rest for z in vertices(k[0])}
        newcand = [newA[x]|newA[y] for x,y in combinations(newA,2)]
        newcand += [newA[z]|(completed[0]&completed[z]&rest) for z in newA]
        assert len(set(newcand))==6 and all(not free(k,a) for a in newcand)
        assert all((a&((1<<n)-1))==b for a,b in zip(newcand,candidates))
        for a in candidates:
            assert all(s&a for s in maxima)
            assert not free(h,a)
            failures += 1
    print('r, order, cap, both remainder ranks, distinct failed tests by sign:',
          r,n,c,(c-1,c-1),failures)
    return (g,sides),(completed,[graph(n+6,h+bare+extra) for h in (red,blue)])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for r in (1,3,4,6):
        verify(r)
