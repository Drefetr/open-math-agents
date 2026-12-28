"""Exact small certificates for Restricted.md. Requires Python 3.10+."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Rewire.resistant import (ALLOWED, CORE, LINK, W, adjacency, free,
                              free_sets, mask, triangles)

PROFILES = [
    [1, 5, 8, 10, 11, 15, 19, 22, 25, 28, 31],
    [3, 7, 9, 10, 15, 18, 21, 26, 27, 32],
    [0, 5, 6, 14, 17, 20, 23, 25, 29, 31],
    [2, 4, 5, 6, 11, 12, 18, 22, 24, 28, 30],
    [3, 6, 10, 14, 16, 17, 19, 21, 25, 27, 31],
    [3, 7, 10, 13, 15, 17, 18, 21, 25, 27, 31],
]
CROSS = [(0, 2), (0, 3), (1, 2), (1, 3)]


def cores():
    assert max(s.bit_count() for s in free_sets(CORE, 21)) == 7
    for i in range(2):
        h = CORE | LINK[i]
        # The added edge 23 kills none of the maxima we use.
        tops = [s for s in free_sets(h | {(2, 3)}, 21) if s.bit_count() == 7]
        pool = list(free_sets(h-ALLOWED[i], 21))
        assert all(any(not s & t for t in tops) for s in pool)
        assert (len(tops), len(pool)) == [(92, 6605), (90, 5343)][i]
        # The required edges remain mandatory even with 23 added.
        mandatory = [e for e in h-ALLOWED[i] if e[0] in W]
        assert len(mandatory) == (9, 11)[i]
        for e in mandatory:
            assert any(s.bit_count() == 8 for s in free_sets((h-{e}) | {(2, 3)}, 21))
        # Adding 01 instead or as well retains both edges to 18.
        for e in [(0, 18), (1, 18)]:
            edges = (h-{e}) | {(0, 1), (2, 3)}
            assert any(s.bit_count() == 8 for s in free_sets(edges, 21))
        print('Sign, restricted sevens, relaxed candidates, hits, mandatory',
              i, len(tops), len(pool), 0, len(mandatory))


def first_layer():
    # Single copy per cross pair. The proof handles arbitrary repetitions.
    h = set(CORE)
    marked = [set(link) for link in LINK]
    expected = set()
    for j, (a, c) in enumerate(CROSS):
        z = c ^ 1
        x = 21 + 3*j
        h |= {(x, x+1), (x+1, x+2), (z, x+2)}
        h |= {(q, x) for q in range(4, 21) if (z, q) in CORE}
        h.add(tuple(sorted((x, 23 + 3*(j ^ 2)))))
        sign = 0 if (a, c) in LINK[1] else 1
        marked[sign] |= {(a, x), (c, x)}
        expected.add((a, c, x))
    host = h | marked[0] | marked[1]
    assert triangles(host, 33) == expected
    for group in marked:
        assert not triangles(h | group, 33)
    g = adjacency(host, 33)
    assert all(free(mask(r), g) for r in PROFILES)
    assert set().union(*map(set, PROFILES)) == set(range(33))
    assert all(len(set(r) & set(W)) == 1 for r in PROFILES)
    assert all(len(set(r) & set(range(x, x+3))) == 1
               for r in PROFILES for x in range(21, 33, 3))
    assert {22, 25, 28, 31} <= set(PROFILES[0])
    for i in range(2):
        c = 3-i
        x = 21 + 3*CROSS.index((0, c))
        assert g[0] & g[x] == 1 << c
        assert (0, x) in marked[1-i] and (c, x) in marked[1-i]
        assert not triangles(h | marked[i] | {(0, x)}, 33)
        # Every maximum core part through this guard, using the missing
        # link 0,z, forces x. Disregard the separate edges and the guard.
        guard = mask(PROFILES[0])
        link = 1 | (1 << (c ^ 1))
        tests = [t for t in free_sets(h | marked[i], 33)
                 if t.bit_count() == 11 and not t & guard and link & t == link]
        assert tests and all(t >> x & 1 for t in tests)
        print('Sign, one added contact, maxima requiring it', i, (0, x), len(tests))
    # No need to assume a saturated subclass. Test every pure maximum.
    count = 0
    for s in free_sets(h, 33):
        assert s.bit_count() <= 11
        if s.bit_count() == 11 and not (s & 3 and s & 12):
            count += 1
            assert all(s & mask(r) for r in PROFILES)
    assert count == 1948
    print('First layer order, upper rank, pure maxima, covering profiles',
          33, 11, count, len(PROFILES))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    cores()
    first_layer()
