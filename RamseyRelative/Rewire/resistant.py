"""Counterexample to arbitrary boundary deletions. Python 3.10+, no packages."""
from itertools import combinations
from collections import Counter

P, V = 40, 41
W, GUARDS = range(4), range(29, 40)
LINK = ({(0, 3), (1, 2)}, {(0, 2), (1, 3)})
ROWS = (
    (4, 18, 19), (7, 14, 18, 20), (10, 13, 15, 17), (5, 11, 12),
    (7, 10, 14), (9, 16), (7, 8, 13, 15), (19,), (14, 17, 18, 20),
    (13, 17, 19, 20), (20,), (13, 16, 17, 20), (15, 17, 19), (14,),
    (15,), (16, 20), (18,), (), (), (), (),
)
CORE = {(i, j) for i, row in enumerate(ROWS) for j in row}
PAIRS = {(21+2*j, 22+2*j) for j in range(4)}
PROFILES = (
    (2, 4, 5, 6, 11, 12, 18), (3, 7, 9, 10, 15, 18),
    (3, 7, 10, 13, 15, 17, 18), (1, 5, 8, 10, 11, 15, 19),
    (3, 6, 10, 14, 16, 17, 19), (0, 5, 6, 14, 17, 20),
)
TYPES = (0, 0, 0, 1, 2, 3, 3, 4, 4, 5, 5)
WORDS = (14, 5, 3, 13, 15, 11, 4, 1, 9, 0, 10)
BASE = CORE | PAIRS | {(q, P) for q in GUARDS}
for q, a, w in zip(GUARDS, TYPES, WORDS, strict=True):
    BASE.update((i, q) for i in PROFILES[a])
    BASE.update((21+2*j+((w >> j) & 1), q) for j in range(4))
BARE = BASE | {(P, V)}
MARKED = LINK[0] | LINK[1] | {(i, V) for i in W}
HOST = BARE | MARKED
ALLOWED = (
    {(0, 3), (1, 2), (0, 4), (2, 13), (2, 15), (3, 11), (3, 12)},
    {(0, 2), (1, 3), (0, 4), (1, 20), (2, 13)},
)


def mask(seq):
    return sum(1 << i for i in seq)


def adjacency(edges, n):
    g = [0]*n
    for i, j in edges:
        assert 0 <= i < j < n
        g[i] |= 1 << j
        g[j] |= 1 << i
    return g


def free_sets(edges, n):
    """Serialize the independent subsets once each, with low memory use."""
    g = adjacency(edges, n)

    def walk(rem, s):
        yield s
        while rem:
            x = rem & -rem
            rem ^= x
            yield from walk(rem & ~g[x.bit_length()-1], s | x)

    return walk((1 << n)-1, 0)


def free(s, g):
    return all(not (s >> i & 1 and s & a) for i, a in enumerate(g))


def triangles(edges, n):
    return {t for t in combinations(range(n), 3) if set(combinations(t, 2)) <= edges}


def host():
    assert len(CORE) == 45 and len(HOST) == 187 and len(BARE) == 179
    tri = triangles(HOST, V+1)
    assert tri == {(i, j, V) for i, j in LINK[0] | LINK[1]}
    assert not any(set(combinations(t, 2)) <= HOST for t in combinations(range(V+1), 4))
    assert MARKED == {e for t in tri for e in combinations(t, 2)}
    assert free(mask(GUARDS) | (1 << V), adjacency(BARE, V+1))
    for i in range(2):
        h = BARE | LINK[i] | {(2*i, V), (2*i+1, V)}
        assert not triangles(h, V+1) and adjacency(h, V+1)[V].bit_count() == 3
    sizes = Counter(s.bit_count() for s in free_sets(BARE, V+1)
                    if not (s >> V and s & 3 and s & 12))
    assert sizes.total() == 1489080 and max(sizes) == 12 and sizes[12] == 4195
    print('Host edges, bare, safe sizes 0 through 12', len(HOST), len(BARE),
          [sizes[i] for i in range(13)])

    # Independent, much smaller safety certificate by subsets of guards.
    core = list(free_sets(CORE, 21))
    assert len(core) == 4288 and max(map(int.bit_count, core)) == 7
    ranks = []
    for j in range(64):
        contacts = mask({x for a in range(6) if j >> a & 1 for x in PROFILES[a]})
        ranks.append(max(s.bit_count() - int(bool(s & 3 and s & 12))
                         for s in core if not s & contacts))
    worst = [0]*12
    for u in range(1 << len(GUARDS)):
        types = var = 0
        first = (u & -u).bit_length()-1
        for j in range(11):
            if u >> j & 1:
                types |= 1 << TYPES[j]
                var |= WORDS[j] ^ WORDS[first]
        k = u.bit_count()
        worst[k] = max(worst[k], k+4-var.bit_count()+ranks[types])
    assert max(worst) == 11
    print('Maximum safe sizes off p by guard count, less one', worst)


def deletion_certificate(i):
    graph = CORE | LINK[i]
    ind = list(free_sets(graph, 21))
    assert max(map(int.bit_count, ind)) == 7
    top = [s for s in ind if s.bit_count() == 7]
    allowed = set()
    for edge in sorted(e for e in graph if e[0] in W):
        rank = max(s.bit_count() for s in free_sets(graph-{edge}, 21))
        assert rank in (7, 8)
        if rank == 7:
            allowed.add(edge)
        else:
            s = next(s for s in free_sets(graph-{edge}, 21) if s.bit_count() == 8)
            witness = s | mask([P, 21, 23, 25, 27])
            assert witness.bit_count() == 13
            assert free(witness, adjacency((BASE | LINK[i])-{edge}, V))
    assert allowed == ALLOWED[i]
    pool = list(free_sets(graph-allowed, 21))
    assert (len(ind), len(top), len(pool)) == [(3786, 96, 6605), (3768, 94, 5343)][i]
    assert all(any(not s & t for t in top) for s in pool)
    print('Sign', i, 'core independent sets, sevens, relaxed candidates, hits',
          len(ind), len(top), len(pool), 0, 'allowed', sorted(allowed))

    high = [t for t in top if (t & 15).bit_count() <= 1]
    remaining = sum(all(s & t for t in high) for s in pool)
    assert len(high) == 57 and remaining == (125, 113)[i]
    print('Sign', i, 'upper tests, survivors, lower tests', len(high), remaining,
          len(top)-len(high))

    # Direct overflow witnesses for all guard deletions, independent of the proof.
    old = BASE | LINK[i]
    g = adjacency(old, V)
    assert g[P] == mask(GUARDS) and free(mask(GUARDS), g)
    for q in GUARDS:
        t = next(t for t in top if not t & g[q])
        extra = [x if not (g[q] >> x & 1) else y for x, y in PAIRS]
        witness = t | mask([P, q] + extra)
        assert witness.bit_count() == 13
        assert free(witness, adjacency(old-{(q, P)}, V))
    assert len([e for e in old if e[0] in W or P in e]) == 38
    print('Sign', i, 'guard overflows', len(GUARDS))


def addition(i):
    old = BASE | LINK[i]
    add = [(1, 3), (1, 2)][i]
    left = {x for x, y in BASE if y == 38}
    assert left == {0, 5, 6, 14, 17, 20, 21, 23, 25, 27}
    right = {P, 2, 3}
    # The new vertex numbered 41 reuses the former root label.
    out = old | {add, (41, 42)} | {(x, 41) for x in left} | {(x, 42) for x in right}
    assert not triangles(out, 43)
    sizes = Counter(s.bit_count() for s in free_sets(out, 43))
    assert max(sizes) == 12
    print('Sign', i, '43-vertex repair, added link, independent sets, cap',
          add, sizes.total(), max(sizes))
    # A different good signing also realizes this new link graph off the root.
    chosen = LINK[i] | {add, (0, V)}
    assert not triangles(BARE | chosen, 42)
    assert not triangles(BARE | (MARKED-chosen), 42)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    host()
    for sign in range(2):
        deletion_certificate(sign)
        addition(sign)
