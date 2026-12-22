"""Check the mask witnesses independently. Use PureResidual.cpp for completeness."""
import csv
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path


def masks(s, size, width):
    a = tuple(map(int, s.split()))
    assert len(a) == size and all(0 <= v < 1 << width for v in a)
    return a


def members(s):
    while s:
        bit = s & -s
        yield bit.bit_length()-1
        s ^= bit


def edge(g, s):
    return any(g[i] & s for i in members(s))


def adjacency(g, k):
    for i, row in enumerate(g):
        assert row.bit_count() <= k and not (row >> i & 1)
        for j in members(row):
            assert g[j] >> i & 1
            assert not edge(g, row & g[j])


def check(row):
    k, d, p, e, u, visits = map(int, (row[s] for s in
        ('cap', 'd', 'pure', 'edges', 'union', 'visits')))
    assert visits > 0 and p > 0
    g = masks(row['interiorMasks'], d, d)
    q = masks(row['contactMasks'], p, d)
    a = masks(row['pureMasks'], p, p)
    adjacency(g, k)
    adjacency(a, k)
    assert sum(x.bit_count() for x in a) == 2*e
    assert ''.join(sorted(str(s.bit_count()) for s in q)) == row['sortedWeights']
    assert reduce(or_, q).bit_count() == u
    for i, nb in enumerate(g):
        assert nb.bit_count() + sum(s >> i & 1 for s in q) <= k
    for j, s in enumerate(q):
        assert not edge(g, s) and not edge(a, a[j])
        assert all(not (s & q[i]) for i in members(a[j]))
        assert s.bit_count() + a[j].bit_count() <= k

    # Generate every independent pure subset and complete to size k+1 inside D.
    for h in range(1 << p):
        if edge(a, h):
            continue
        remaining = set(range(d))
        for j in members(h):
            remaining.difference_update(members(q[j]))
        for c in combinations(remaining, k+1-h.bit_count()):
            t = sum(1 << i for i in c)
            assert any(edge(g, g[i] & t) for i in c)
    return k, d, p, e, row['sortedWeights'], u


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with Path(__file__).with_name('PureResidual.csv').open() as src:
        keys = [check(row) for row in csv.DictReader(src)]
    assert len(set(keys)) == len(keys)
    assert Counter(k[:2] for k in keys) == {(4, 6): 8, (5, 8): 18, (5, 9): 1,
        (6, 10): 159, (6, 11): 2, (7, 13): 63, (7, 14): 1}
    print('Verified witnesses', len(keys))
    print('Rows by (cap, base size)', sorted(Counter(k[:2] for k in keys).items()))
