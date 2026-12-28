"""Exact guard-deletion and exchange controls for Mixed.md. Python 3.10+."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Blockage import mixed as base
from Blockage.mixed_example import ROWS, MIXED
from glue import vertices, graph, simple_tf


def mask(items):
    return sum(1 << t for t in items)


def independent(k, labels):
    sets = [0]
    for i in vertices(labels):
        sets += [s | (1 << i) for s in sets if not s & k[i]]
    return sets


def regions(k, pool, seeds):
    """Union of the components in pool meeting seeds."""
    reached = seeds & pool
    while True:
        more = reached
        for w in vertices(reached):
            more |= k[w] & pool
        if more == reached:
            return reached
        reached = more


def exchange(k, other, M, Z, p, a, cc, E, R, P, S, g, counts):
    U, V = M & ~Z, Z & ~M
    common = other[a] & other[cc] & P & (M | Z) & ~g
    left = regions(k, U | V, U & E)
    right = regions(k, U | V, V & R)
    if left & right:
        counts['connected'] += 1
        return
    # The only possible retained link in the attempted exchange is a,c'.
    switched = (M & ~left & ~g) | (V & left) | (1 << p) | (1 << cc)
    if switched.bit_count() > M.bit_count():
        assert (switched >> a & 1) and common & switched
        counts['opposite'] += 1
        return
    assert Z.bit_count() + 1 == M.bit_count()
    central = regions(k, U | V, 1 << a)
    assert central & E and central & S & ~P == S & ~P
    assert right & S & P & U and not right & central
    counts['split'] += 1


def check(k, other, p, W, P, C, counts, selected=None):
    point = 1 << p
    labels = point | W | P
    E = k[p] & P
    old = independent(k, labels)
    assert max(map(int.bit_count, old)) <= C
    top = [s for s in old if s.bit_count() == C]
    near = [s for s in old if s.bit_count() == C-1 and not s & point]
    edits = {}
    for g in vertices(E):
        cut = list(k)
        cut[p] ^= 1 << g
        cut[g] ^= point
        altered = independent(cut, labels)
        level = [s for s in altered if s.bit_count() == C]
        edits[g] = cut, max(map(int.bit_count, altered)), level
    results = []
    for S in old:
        if S & point or (S & W).bit_count() != 2:
            continue
        u, v = vertices(S & W)
        if u ^ v == 1 or not all(S & t for t in top):
            continue
        if selected is not None:
            assert S == selected
        counts['stars'] += 1
        mains = [t for t in top if not t & point and t & S & W]
        assert all(t & W == S & W for t in mains)
        for a, c in ((u, v), (v, u)):
            aa, cc = a ^ 1, c ^ 1
            R = k[cc] & P
            avail = R & ~(k[aa] | S)
            clean = avail & ~E
            for x in vertices(avail & E):
                g = 1 << x
                D = point | (1 << aa) | clean | g
                counts['trials'] += 1
                residual = [t for t in mains if not t & clean]
                coverage = all(t & g for t in residual)
                overflow = [t for t in mains if t & E == g]
                miss = [t for t in near if not t & S and t & E == g]
                assert all(not t & W & ~(1 << aa) for t in miss)
                cut, cap, level = edits[x]
                assert not D & S and base.ind(cut, S) and base.ind(cut, D)
                assert (cap > C) == bool(overflow)
                assert {t ^ point for t in level if not t & S} == set(miss)
                assert coverage == all(t & D for t in level)
                for M, Z in product([t for t in mains if t & R == g], overflow + miss):
                    exchange(k, other, M, Z, p, a, cc, E, R, P, S, g, counts)
                if coverage and not overflow and not miss:
                    counts['success'] += 1
                    if residual:
                        counts['nonempty'] += 1
                    results.append((x, tuple(vertices(D)), len(level) - len(top)))
    return sorted(results)


def small(extra):
    host, bare, sides = base.data(extra)
    W = mask(base.W)
    safe = [s for s in independent(bare, (1 << len(host)) - 1)
            if all(base.ind(host, host[i] & s) for i in vertices(s))]
    counts = Counter()
    for h, other in (sides, sides[::-1]):
        for exterior in range(256):
            P = exterior << 6 | (3 << 14 if extra else 0)
            C = max(s.bit_count() for s in safe if not s & ~(P | 63))
            check(h, other, base.p, W, P, C, counts)
    print('Extra centres', extra, sorted(counts.items()))


def examples():
    for b, rows in ROWS.items():
        n = len(rows)
        p = n + b
        edges = [(i, j) for i, row in enumerate(rows) for j in row]
        edges += [(p, i) for i in range(n, p)]
        k = graph(p+1, edges+[(0, 2), (1, 3)])
        other = graph(p+1, edges+[(0, 3), (1, 2)])
        S = mask(MIXED[b])
        counts = Counter()
        good = check(k, other, p, 15, mask(range(4, p)), b+1, counts, S)
        assert [x for x, _, _ in good] == ({6:[16], 7:[17, 20]}[b])
        for x, D, _ in good:
            cut_edges = [e for e in edges if e != (p, x)] + [(0, 2), (1, 3)]
            additions = [(p+1, p+2)] + [(p+1, i) for i in vertices(S)] + [(p+2, i) for i in D]
            output = graph(p+3, cut_edges + additions)
            assert simple_tf(output)
            assert max(map(int.bit_count, independent(output, (1 << (p+3))-1))) == b+1
        print('Blue cap', b+1, good, sorted(counts.items()))


def branches(marked):
    # Explicit failures of the prescribed guard test for different reasons.
    a, aa, c, cc, p, g = range(6)
    edges = [(p, g), (g, cc)]
    red = [(a, cc), (aa, c)]
    blue = [(a, c), (aa, cc)]
    if marked:
        y, z, v = range(6, 9)
        edges += [(aa, z)]
        blue += [(y, a), (y, cc)]
        S = mask([a, c])
        M = Z = mask([a, c, g, y, z])
        C, reason = 5, 'opposite'
    else:
        e, h, x, j, t, z, v = range(6, 13)
        edges += [(p, e), (e, x), (x, a), (e, t), (t, c),
                  (h, j), (h, cc), (z, aa)]
        S = mask([a, c, j])
        M = mask([a, c, g, e, j, z])
        Z = mask([g, h, x, t, z])
        C, reason = 6, 'split'
    edges += [(p, v)]
    red += [(a, v), (aa, v)]
    blue += [(c, v), (cc, v)]
    host = graph(v+1, edges+red+blue)
    k, other = graph(v+1, edges+red), graph(v+1, edges+blue)
    bare = graph(v+1, edges)
    assert simple_tf(k) and simple_tf(other)
    for i in range(v+1):
        for w in vertices(host[i]):
            assert base.ind(host, host[i] & host[w])
            assert bool(host[i] & host[w]) != bool(bare[i] & (1 << w))
    safe = [s for s in independent(bare, (1 << (v+1))-1)
            if all(base.ind(host, host[i] & s) for i in vertices(s))]
    assert max(map(int.bit_count, safe)) == C
    old = independent(k, (1 << v)-1)
    assert S in old and all(t & S for t in old if t.bit_count() == C)
    assert M in old and M.bit_count() == C and Z in old
    assert Z == M or (not Z & S and Z.bit_count() == C-1)
    P = mask(range(5, v))
    E, R = k[p] & P, k[cc] & P
    assert M & R == Z & E == 1 << g
    counts = Counter()
    exchange(k, other, M, Z, p, a, cc, E, R, P, S, 1 << g, counts)
    assert counts == {reason:1}
    check(k, other, p, 15, P, C, Counter())
    print('Branch', reason, 'at cap', C)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    examples()
    branches(False)
    branches(True)
    small(False)
    small(True)
