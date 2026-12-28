"""Finite controls for the constructions in Gluing.md. No optimizer required."""

from itertools import combinations, product
from functools import lru_cache
from math import comb


def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def edge(h, x, y):
    h[x] |= 1 << y
    h[y] |= 1 << x


def graph(n, es):
    h = [0] * n
    for x, y in es:
        edge(h, x, y)
    return tuple(h)


def simple_tf(h):
    return all(not (h[x] >> x & 1) and all(not (h[x] & h[y])
               for y in vertices(h[x])) for x in range(len(h)))


def alpha(h):
    @lru_cache(None)
    def visit(s):
        if not s:
            return 0
        x = max(vertices(s), key=lambda v: (s & h[v]).bit_count())
        t = s ^ (1 << x)
        return max(visit(t), 1 + visit(t & ~h[x]))
    return visit((1 << len(h)) - 1)


def glue(h, pairs):
    """Use original open neighbourhoods for *all* edits. Loops flag failure."""
    n = len(h)
    old = [v for pair in pairs for v in pair]
    assert len(set(old)) == 2*len(pairs) and all(0 <= v < n for v in old)
    out = list(h) + [0]*len(pairs)
    for j, (x, y) in enumerate(pairs):
        edge(out, n+j, x)
        edge(out, n+j, y)
        for a in vertices(h[x]):
            out[a] |= h[y]
        for b in vertices(h[y]):
            out[b] |= h[x]
        for i in range(j):
            if any((h[x] | h[y]) >> b & 1 for b in pairs[i]):
                edge(out, n+i, n+j)
    return tuple(out)


def candidates(h):
    """A pair works alone iff there is no old walk of length 1, 2 or 4."""
    two = [0]*len(h)
    for x, row in enumerate(h):
        for y in vertices(row):
            two[x] |= h[y]
    return [(x, y) for x, y in combinations(range(len(h)), 2)
            if not (h[x] >> y & 1 or h[x] & h[y] or two[x] & two[y])]


def ledger_test(n, c, degree_sum, debt):
    """Coarse two-side test. True guarantees enough pairs. See Gluing.md."""
    left = n - 2*(debt-1)*(1+c*c)
    return left >= 2 and 4*comb(left, 2) > degree_sum*(c+(c-1)**3)


def exhaustive():
    total = successes = multiple = 0
    for n in range(1, 7):
        es = list(combinations(range(n), 2))
        for mask in range(1 << len(es)):
            h = graph(n, (es[i] for i in vertices(mask)))
            if not simple_tf(h):
                continue
            total += 1
            a = alpha(h)
            options = candidates(h)
            bound = sum(row.bit_count() for row in h)*(a+(a-1)**3)
            assert 2*(comb(n, 2)-len(options)) <= bound
            for pair in es:
                out = glue(h, [pair])
                assert simple_tf(out) == (pair in options)
                if pair in options:
                    assert alpha(out) <= a
                    successes += 1
            # Check all matchings of individually admissible pairs.
            for size in range(2, n//2+1):
                for ps in combinations(options, size):
                    if len({v for p in ps for v in p}) != 2*size:
                        continue
                    out = glue(h, ps)
                    if simple_tf(out):
                        assert alpha(out) <= a
                        multiple += 1
                    if all(not any(h[x] & h[y] or h[x] >> y & 1
                                   for x, y in product(p, q))
                           for p, q in combinations(ps, 2)):
                        assert simple_tf(out)
    print(f'Labelled triangle-free graphs through 6: {total}, '
          f'one-pair successes: {successes}, larger successes: {multiple}')


def controls(c):
    # The unextendible red side in Obstruction.md. Assign four different
    # vertices of block 0 to its four neighbours in a star skeleton.
    sizes = [3 + (c - 15 + i)//5 for i in range(5)]
    start = [2*sum(sizes[:i]) for i in range(5)]
    h = graph(2*c, ((s+x, s+m+y) for s, m in zip(start, sizes)
                    for x in range(m) for y in range(m)))
    pairs = [(i-1, start[i]) for i in range(1, 5)]
    out = glue(h, pairs)
    assert simple_tf(out) and len(out) == 2*c+4 and alpha(out) == alpha(h) == c
    # Force adjacent anchors in one block to test the new-new edges.
    test = glue(h, [(0, start[1]), (sizes[0], start[2])])
    assert test[-1] >> (len(test)-2) & 1 and simple_tf(test) and alpha(test) == c
    print(f'C={c}, fixed red side {len(h)} -> {len(out)}, alpha={alpha(out)}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    # Two parallel pairs between copies of K2 would create triangles.
    k = graph(4, [(0, 1), (2, 3)])
    assert all(pair in candidates(k) for pair in [(0, 2), (1, 3)])
    assert not simple_tf(glue(k, [(0, 2), (1, 3)]))
    assert simple_tf(glue(k, [(0, 2)])) and alpha(glue(k, [(0, 2)])) == 2
    assert ledger_test(4, 2, 8, 1) is False  # equality in the crude bound
    # Three-block triangle with a central adjacent pair. Each end is C5.
    t = graph(12, [(5,6)] + [(s+i,s+(i+1)%5) for s in (0,7) for i in range(5)])
    out = glue(t, [(0,5),(6,7),(2,9)])
    assert simple_tf(out) and len(out) == 15 and alpha(out) <= alpha(t) == 5
    exhaustive()
    for cap in (15, 19, 20, 21):
        controls(cap)
