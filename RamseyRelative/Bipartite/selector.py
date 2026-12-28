"""Finite checks for Selector.md. Run from the repository root with python3 -B."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Private'))
from pivot import EDGES, graph, profile, simple_tf, output, vertices


def union(sets):
    result = 0
    for s in sets:
        result |= s
    return result


def check(m):
    n = 2*m+4
    bags = (range(2), range(2, 2+m), range(2+m, 2+2*m), range(2+2*m, n))
    j = graph(n, [(i,k) for i in range(3)
                  for i,k in product(bags[i], bags[i+1])])
    assert simple_tf(j)
    L, S, H, R = [sum(1 << i for i in bag) for bag in bags]
    l, s, h, r = [1 << bag[0] for bag in bags]
    rank, sets = profile(j)
    f, b = (1 << n)-1, m+2
    assert rank[f] == b
    tops = {i for i in sets if i.bit_count() == b}
    assert tops == {L|H, S|R}
    assert all(any(not i & ~B for B in (L|H, S|R, L|R)) for i in sets)
    rows = [i for i in sets if rank[f ^ i] < b]
    assert len(rows) == 9 and all(not i & (S|H) for i in rows)
    anchors = [(a,z) for a,z in product(rows, repeat=2)
               if rank[f & ~(a|z)] <= b-2]
    assert all(a|z == L|R for a,z in anchors)
    a, z, e = l|r, (l|r)<<1, L|R
    assert (a,z) in anchors and not a & z and e in sets
    assert all(rank[f & ~(i|e)] <= b-2 for i in (a,z))
    # Upper ranks pass with U=A, W=A' and T the second point of S.
    upper = (a, s, z, a, h, z, s << 1)
    d = graph(7, EDGES)
    free = profile(d)[1]
    assert all(i in sets for i in upper)
    assert all(not upper[i] & upper[k] for i,k in EDGES)
    violations = []
    for subset in free:
        mask = union(upper[k] for k in vertices(subset))
        if subset.bit_count() + rank[f & ~mask] > b+1:
            violations.append(subset)
    assert violations == [sum(1 << k for k in (0,2,3,5))]
    # Both directions of every outside bipartite transversal.
    outside = [i for i in sets if not i & e]
    trials = 0
    for y,v in product(outside, repeat=2):
        if rank[f & ~(y|v)] >= b:
            continue
        trials += 1
        active, = [i for i in tops if not y & i]
        lower = S if y & S else H
        assert lower in sets and lower.bit_count() == b-2
        assert all(not u & lower for u in sets if u & active)
    assert trials == 2*((1 << m)-1)**2
    # Unanchored extension. Check all subsets, including nonmaximal ones.
    flex = (s, z, a, h, s<<1, z|r, h<<1)
    output(j, flex, b)
    bounds = []
    for B in (L|H, S|R, L|R):
        bounds.append([max(k - (B & union(flex[i] for i in vertices(q))).bit_count()
                           for q in free if q.bit_count() == k)
                       for k in range(1,5)])
    assert len(anchors) == 49
    assert bounds == [[1, 1, 1, 1], [1, 1, 1, 1], [1, 2, 1, 0]]
    print('m, anchors, ordered outside pairs, worst deficits', m, len(anchors), trials, bounds)
    return bounds


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for m in range(3,6):
        check(m)
