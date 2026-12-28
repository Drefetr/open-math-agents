"""Compare boundary heights to direct maximum independent sets and forced edits."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import graph, simple_tf, vertices, edge
from blocker import independent, neighbours


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def profile(h):
    """Independent direct enumeration, no recurrence for a glued graph."""
    sets = [s for s in range(1 << len(h)) if independent(h,s)]
    return lambda avail: max(s.bit_count() for s in sets if s & avail == s)


def board(h, B, U=0):
    rest = ((1 << len(h))-1) ^ B
    alpha = profile(h)
    out = []
    for T in subsets(B):
        exterior = rest & ~neighbours(h,T)
        g = T.bit_count()+alpha(exterior)
        minus = T.bit_count()+alpha(exterior & ~U)
        out.append((T, g, minus, neighbours(h,T) & T))
    return out


def edit(h, J, stars):
    n = len(h)
    out = list(h) + [s << n for s in J]
    for i,A in enumerate(stars):
        for x in vertices(A):
            out[x] &= ~A
            edge(out,x,n+i)
    return tuple(out)


def value(h, table, J, stars):
    best = 0
    alpha = profile(J)
    for T,g,_,_ in table:
        if any(not any(A >> x & A >> y & 1 for A in stars)
               for x,y in combinations(vertices(T),2) if h[x] >> y & 1):
            continue
        valid = sum(1 << i for i,A in enumerate(stars) if not A & T)
        best = max(best, g + alpha(valid))
    return best


def root(table, C, A):
    for T,g,minus,endpoints in table:
        if not endpoints and minus == C and not T & A:
            return False
        if g > C and not endpoints & ~A:
            return False
    return True


def controls():
    single = double = incompatible = over = 0
    n = 4
    pairs = list(combinations(range(n),2))
    whole = (1<<n)-1
    for mask in range(1 << len(pairs)):
        h = graph(n,[pairs[i] for i in vertices(mask)])
        if not simple_tf(h):
            continue
        c = profile(h)(whole)
        for W in subsets(whole):
            for U in subsets(whole ^ W):
                if neighbours(h,U) & (W|U):
                    continue
                b = board(h,W,U)
                for A in subsets(W):
                    k = edit(h,[0],[A|U])
                    assert simple_tf(k)
                    exact = profile(k)((1 << (n+1))-1)
                    assert root(b,c,A) == (exact <= c)
                    single += 1
            if W.bit_count() > 3:
                continue
            table = board(h,W)
            for a,b in product(subsets(W),repeat=2):
                for J in ((0,0),(2,1)):
                    k = edit(h,J,[a,b])
                    assert simple_tf(k) == (not J[0] or not a & b)
                    if not simple_tf(k):
                        continue
                    got = value(h,table,J,[a,b])
                    assert got == profile(k)((1 << (n+2))-1)
                    double += 1
                    if got > c and root(table,c,a) and root(table,c,b):
                        incompatible += 1
                        if J[0]:
                            over += 1
    assert incompatible and over
    print('One-root, two-root plans:', single, double)
    print('Joint failures after individual successes:', incompatible,
          'of which adjacent new vertices:', over)


def minimal_link():
    # The first colouring of Obstruction.md with the two optional P edges
    # omitted. Five balanced blocks of size 3+3 and the cone vertex.
    r = [(2*i,2*i+1) for i in range(5)]
    b = [(0,2),(3,4),(0,5),(1,6),(7,8),(1,9)]
    # With all 10 literals available on the boundary, each block with
    # a nonempty trace contributes its two endpoints or a literal plus
    # its two guards. Empty trace contributes the two guards on one shore.
    table = []
    link = graph(10,r)
    for T in range(1024):
        g = sum(3 if ((T >> (2*i)) & 3) in (1,2) else 2 for i in range(5))
        table.append((T,g,g,T & neighbours(link,T)))
    singletons = set()
    for A in range(1024):
        bad = [e for e in r if all(A >> x & 1 for x in e)]
        bad += [e for e in b if not any(A >> x & 1 for x in e)]
        assert bad
        if len(bad)==1:
            singletons.add(bad[0])
        if independent(link,A):
            assert not root(table,15,A)
    assert len(singletons)==len(r+b)
    assert root(table,15,3)  # delete the first within-block literal edge
    assert not any(g>15 for _,g,_,_ in table)
    print('Minimal failed signing, individually relaxable clauses:', len(singletons))
    print('Red repair by releasing one edge and taking its two endpoints: pass')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    controls()
    minimal_link()
