"""Seven-site controls for Boundary.md. Run with python3 -B."""
from itertools import combinations, combinations_with_replacement, product
from example import (R, B, W, P, p, a, g, guard, mask, build, graph,
                     independent, simple_tf, vertices)
from glue import alpha

edges = [(0,3),(0,5),(1,4),(1,5),(2,5),(2,6),(3,6),(4,6)]
labels = ((1,2,3),(0,2,4),(3,4,5),(0,))


def boundaries(n=0, ind=(0,)):
    # Each labelled graph occurs exactly once. At each vertex, choose an
    # independent old neighbourhood and discard graphs of rank over three.
    if n == 7:
        yield ind
        return
    for neigh in ind:
        more = tuple((1 << n) | s for s in ind if not s & neigh)
        if all(t.bit_count() <= 3 for t in more):
            yield from boundaries(n + 1, ind + more)


def obstruction():
    counts = {}
    for ind in boundaries():
        triples = [t for t in ind if t.bit_count() == 3]
        union = 0
        for s in ind:
            if all(s & t for t in triples):
                union |= s
        assert any(t.bit_count() == 2 and not t & union for t in ind)
        counts[union.bit_count()] = counts.get(union.bit_count(), 0) + 1
    print('Seven labelled sites, rank at most three:', sum(counts.values()),
          'by union size', sorted(counts.items()))


def gadget():
    k = graph(7, edges)
    assert simple_tf(k) and alpha(k) == 3
    assert all(independent(k, mask(s)) for s in labels)
    ind = [s for s in range(128) if independent(k,s)]
    for pattern in range(16):
        x,y,z,t = (bool(pattern & 1 << i) for i in range(4))
        used = 0
        for j in vertices(pattern):
            used |= mask(labels[j])
        rank = max(s.bit_count() for s in ind if not s & used)
        assert (rank <= 1) == (x and z and (y or t))
        assert (rank <= 2) == (x or y or (z and t))


def both_signs(h):
    # H[P] stays fixed. Indices 0..6 are new, so move P up by one.
    classes = ([g(R[0]),g(B[0])],[g(R[1])],[g(B[1])],[a(0,0)])
    output = graph(15, edges
                   + [(u+1,w+1) for u,w in combinations(P,2) if h[u] & 1 << w]
                   + [(u+1,w) for row,L in zip(classes,labels) for u in row for w in L])
    assert simple_tf(output) and alpha(output) == 5


def path(h,x,y,z):
    # Here x and z are supplements. Use 0,1,14 for the path.
    rest = [(i,j) for i,j in combinations(W+P,2) if h[i] & 1 << j]
    return graph(15, rest + [(0,1),(1,14)]
                 + [(0,j) for j in vertices(mask(R)|x)]
                 + [(1,j) for j in vertices(y)]
                 + [(14,j) for j in vertices(mask(B)|z)])


def check(h,closed):
    ext = [s << 6 for s in range(256) if independent(h,s << 6)]
    maxima = [s for s in ext if s.bit_count() == 4]
    near = [s for s in ext if s.bit_count() == 3]
    if closed:
        assert maxima == [mask(guard)]
        assert all(any(s & mask(guard) == 1 << u for s in near) for u in guard)
        assert max(s.bit_count() for s in ext if not s & mask(guard)) == 2
        both_signs(h)
    tight = [s for s in near if any(not h[i] & 1 << j and not s & (h[i]|h[j])
                                    for i,j in product(R,B))]
    E = h[p] & mask(P)
    assert all(t & E for t in tight)
    allowed = [[s for s in ext if all(not s & h[w] for w in shore)] for shore in (R,B)]
    ends = [(x,z) for x,z in product(*allowed) if all((x|z) & s for s in maxima)]
    middle = [s for s in ext if all(s & u for u in tight)]
    trim = {(x,z) for x,z in ends if E & ~(x|z) in middle}
    free = {(x,y,z) for x,z in ends for y in middle if not y & (x|z)}
    assert min(((x|z) & E).bit_count() for x,z in trim) == 1
    assert (len(ends), len(trim), len(free)) == ((55,15,27) if closed else (50,17,62))
    # Direct graph check for every triangle-free choice meeting the maxima test.
    for x,z in ends:
        for y in ext:
            if y & (x|z):
                continue
            k = path(h,x,y,z)
            assert simple_tf(k) and ((alpha(k) <= 5) == ((x,y,z) in free))
    for A,O in zip(allowed, (B,R)):
        traces = [s for s in ext if any((s | q).bit_count() == 4 and independent(h,s|q)
                                        for q in (0,1<<O[0],1<<O[1],mask(O)))]
        assert all(any(not (x|z) & s for s in traces)
                   for x,z in combinations_with_replacement(A,2))
    return trim,free


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    gadget()
    obstruction()
    for closed in (True,False):
        (rt,rf),(bt,bf) = [check(h,closed) for h in build(closed)[2]]
        assert not rt & bt and not rf & bf
        common = {(x,z) for x,y,z in rf} & {(x,z) for x,y,z in bf}
        assert len(common) == (0 if closed else 4)
        print('Diagonals',closed,'trimmed pairs, free triples per sign, common ends:',
              len(rt),len(rf),len(common))
