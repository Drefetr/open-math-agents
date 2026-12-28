"""Four marked exterior contacts and an abstract middle obstruction."""
from itertools import combinations, product


def independent(s, edges):
    return all(s & e != e for e in edges)


def mask(*sites):
    return sum(1 << x for x in sites)


def equality():
    X, Y, full = 3, 12, 15
    pairs = list(combinations(range(4), 2))
    # Fixed contact colours 0,0,1,1 for the spokes from w.
    options = [(-1, 1-i//2) if i//2 == j//2 else (-1, 0, 1)
               for i, j in pairs]
    tf = survivors = 0
    for labels in product(*options):
        g = [0]*4
        edges = [[], []]
        for (i, j), colour in zip(pairs, labels):
            if colour < 0:
                continue
            if g[i] & g[j]:
                break
            g[i] |= 1 << j
            g[j] |= 1 << i
            edges[colour].append(mask(i, j))
        else:
            tf += 1
            red, blue = edges
            rows = [s for s in range(16) if independent(s, red)
                    and independent(full ^ s, blue)]
            assert X in rows

            def available(own, choices):
                # t is the target row of the chosen colour at the
                # opposite vertex, u is its other marked colour.
                for t in range(16):
                    if not t & own:
                        continue
                    left = [s for s in choices if not s & t]
                    if len(left) > 1:
                        continue
                    for u in range(16):
                        if u & ~own or u & t or not independent(t | u, red + blue):
                            continue
                        yield t, u, left

            for rc, bc, reds in available(X, rows):
                for bd, rd, blues in available(Y, [full ^ s for s in rows]):
                    if any(not s & rd for s in reds) or any(not s & bc for s in blues):
                        continue
                    survivors += 1
                    assert g == [Y, Y, X, X]
                    assert all(sum(bool(e & (1 << i)) for e in es) == 1
                               for i in range(4) for es in edges)
                    assert rc | bc == X and bd | rd == Y
                    assert all(s.bit_count() == 1 for s in (rc, bc, rd, bd))
    assert (tf, survivors) == (148, 8)
    print('Four contacts, triangle-free labellings, surviving records', tf, survivors)


def middle():
    graph = [mask(i, j) for i, j in [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6),
             (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)]]
    assert all(sum(e & s == e for e in graph) < 3
               for s in range(256) if s.bit_count() == 3)
    sets = [s for s in range(256) if independent(s, graph)]
    b = max(map(int.bit_count, sets))
    assert b == 4
    tops = [s for s in sets if s.bit_count() == b]
    near = [s for s in sets if s.bit_count() == b-1]
    a = d = mask(0, 3)
    y = z = mask(2, 4)
    l = mask(1, 7)
    assert not a & z and not y & d
    eligible = [s for s in sets if all(s & t for t in tops)]
    assert all(s in eligible for s in [a, y, d, z, l])
    assert all(t & (a | y) and t & (d | z) for t in near)
    assert [s for s in eligible if not s & (a | y)] == [l]
    q = {s for s in near if not s & (a | d) or not s & (y | z)}
    assert q == {mask(1, 4, 5), mask(2, 6, 7), mask(1, 3, 5), mask(0, 6, 7)}
    assert all(s & l for s in q)
    assert not any(not s & l and all(s & t for t in q) for s in sets)
    assert mask(0, 2, 6, 7) in tops
    print('Abstract exterior, rank, tops, troublesome traces, outside middle rows',
          8, b, len(tops), len(q), 0)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    equality()
    middle()
