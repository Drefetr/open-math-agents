"""Self-contained exhaustive checks of Search.md. Run without -O."""
from itertools import combinations

V = range(22)
p, v = 20, 21
W = range(4)
E = range(14, 20)
P = range(4, 20)
CORE = range(14)
LINK = ((0, 2), (0, 3), (1, 2), (1, 3))
SPOKES = tuple((i, v) for i in W)
ROWS = (
    (14,), (15,), (16,), (17,), (14, 16), (15, 16, 17, 18, 19),
    (19,), (14, 16, 19), (14, 17, 18, 19), (14, 15, 18),
    (14, 18), (17, 18), (15, 16), (15, 17),
)
BARE = {
    (0, 5), (0, 12), (1, 7), (1, 10), (1, 11), (2, 8), (2, 9),
    (2, 13), (3, 4), (3, 9), (4, 6), (4, 11), (6, 9), (6, 10),
    (7, 13), (8, 12), (10, 13), (11, 12), (p, v),
} | {(i, j) for i in CORE for j in ROWS[i]} | {(j, p) for j in E}
HOST = BARE | set(LINK + SPOKES)
# Each entry is an independent seven-set, in the order used for elimination.
DECK = {
    6: (0x102313, 0x103232, 0x5604A, 0x706A, 0x680C5, 0xE8015,
        0x100F81, 0x1014AC, 0x102968),
    9: (0x100791, 0x102313, 0x18949, 0x102968, 0x102332, 0x1014B4,
        0x1010EC, 0xE5006, 0x98C09),
}


def mask(vertices):
    return sum(1 << i for i in vertices)


def adjacency(edges):
    g = [0] * len(V)
    for i, j in edges:
        assert 0 <= i < j < len(V)
        g[i] |= 1 << j
        g[j] |= 1 << i
    return g


def subsets(vertices, edges):
    """Each independent subset appears once, including the empty one."""
    g = adjacency(edges)
    out = [0]
    for i in vertices:
        out += [s | 1 << i for s in out if not s & g[i]]
    return out


def triangles(edges):
    return [t for t in combinations(V, 3) if set(combinations(t, 2)) <= edges]


def independent_size(family):
    return max(s.bit_count() for s in family)


def check_host():
    tri = triangles(HOST)
    assert tri == [(i, j, v) for i, j in LINK]
    assert not any(set(combinations(t, 2)) <= HOST for t in combinations(V, 4))
    bare = HOST - {e for t in tri for e in combinations(t, 2)}
    assert bare == BARE
    safe = {s for s in subsets(V, bare) if all(s & mask(t) != mask(t) for t in tri)}
    assert len(safe) == 4693 and independent_size(safe) == 7
    assert mask(E) | (1 << v) in safe
    print('Host safe sets, cap', len(safe), independent_size(safe))

    # Independent check using the small fourteen-vertex table.
    core = subsets(CORE, bare)
    assert independent_size(core) == 6
    table = []
    for k in range(7):
        f = [s for s in core if s.bit_count() == k]
        minima = []
        for mixed in [False, True]:
            sizes = [len({j for i in CORE if s >> i & 1 for j in ROWS[i]})
                     for s in f if bool(s & 3 and s & 12) == mixed]
            minima.append(min(sizes, default=None))
            assert all(n >= k - int(mixed) for n in sizes)
        table.append((len(f), *minima))
    print('Core count, minimum guard contacts without and with both shores', table)
    exterior = subsets(P, BARE)
    assert independent_size(exterior) == 6
    # Every exterior nonedge is already visible in a five-set here.
    assert all((i, j) in BARE or any(s.bit_count() == 5 and s >> i & 1 and s >> j & 1
                                     for s in exterior) for i, j in combinations(P, 2))
    print('Exterior counts at sizes 6,5,4',
          [sum(t.bit_count() == k for t in exterior) for k in [6, 5, 4]])
    return safe


def check_deck(colour, edges, tops, free):
    """Inductively retain just inclusion-minimal partial transversals."""
    g = adjacency(edges)
    minimal = {0}
    counts = []
    for t in DECK[colour]:
        assert t in tops
        extensions = set()
        for s in minimal:
            if s & t:
                extensions.add(s)
            else:
                extensions.update(s | 1 << i for i in range(p)
                                  if t >> i & 1 and not g[i] & s)
        minimal = {s for s in extensions
                   if not any(r != s and r & s == r for r in extensions)}
        counts.append(len(minimal))
    assert not minimal
    # Independently check coverage of every maximal independent set avoiding p.
    maximal = [s for s in free if all(s >> i & 1 or g[i] & s for i in range(p))]
    assert all(any(not s & t for t in DECK[colour]) for s in maximal)
    print('Maximal p-free sets, successive minimal transversal counts', len(maximal), counts)


def check_edit(edges, delete=False):
    if delete:
        new = edges - {(1, 7)}
        a, b = mask([p, 2, 3]), mask([0, 1, 6, 7])
        assert all(t & a and t & b for t in subsets(range(v), edges)
                   if t.bit_count() == 7)
        g = adjacency(edges)
        d = [i for i in range(v) if not (g[1] | g[7]) >> i & 1]
        traces = subsets(d, edges)
        assert independent_size(traces) == 5
        assert independent_size([s for s in traces if not s & a]) == 4
    else:
        new = edges | {(4, 13)}
        a, b = mask([p, 0, 1]), mask([2, 3, 7])
    old = subsets(range(v), new)
    assert independent_size(old) == 7
    assert not a & b and a in old and b in old
    top = [s for s in old if s.bit_count() == 7]
    assert all(s & a and s & b for s in top)
    # Build the entire comparison graph, with fresh vertices 21 and 22.
    h = adjacency(new) + [0]
    h[21], h[22] = a | 1 << 22, b | 1 << 21
    for i in range(v):
        h[i] |= ((a >> i & 1) << 21) | ((b >> i & 1) << 22)
    assert all(not h[i] & h[j] for i, j in combinations(range(23), 2) if h[i] >> j & 1)
    ind = [0]
    for i in range(23):
        ind += [s | 1 << i for s in ind if not s & h[i]]
    assert independent_size(ind) == 7
    print('Edited old graph', 'delete 1-7' if delete else 'add 4-13',
          'old seven-sets, new independent sets', len(top), len(ind))


def check_alternating(colour, edges, old, tops, stars):
    assert independent_size(old) == 7 and len(tops) == 28
    assert len(stars) == {6: 72, 9: 84}[colour]
    assert all(s >> p & 1 and not s & mask(E) for s in stars)
    assert mask(E) in old
    print('Alternating link', colour, 'independent sets, maxima, stars',
          len(old), len(tops), len(stars))
    free = [s for s in old if not s >> p & 1]
    for k in [6, 5, 4]:
        tested = [t for t in tops if (t & mask(P)).bit_count() >= k]
        live = [s for s in free if all(s & t for t in tested)]
        counts = tuple(sum(bool(s & 3) + bool(s & 12) == j for s in live)
                       for j in [0, 1, 2])
        print('Exterior cutoff, tests, survivors by shores met', k, len(tested), counts)
        if k == 5:
            assert all(bool(s & 3) != bool(s & 12) for s in live)
            left = mask([0, 1, 4, 8, 9, 13])
            right = {mask([2, 3, 5, 7, x, y]) for x in [6, 10] for y in [11, 12]}
            largest = {s for s in live if not any(s != t and s & t == s for t in live)}
            assert largest == {left} | right
            assert all(s | 1 << p in tops for s in largest)
            assert all(not s & left for s in right)
    assert {s for s in tops if not s & mask([2, 3, 7])} == {
        mask([0, 1, 4, 8, 9, 13, p]), mask([1, 4, 5, 8, 9, 13, p]),
        mask([1, 4, 5, 9, 12, 13, p]),
    }
    check_deck(colour, edges, tops, free)
    check_edit(edges)
    check_edit(edges, delete=True)


def selected(bits, edges):
    return {e for j, e in enumerate(edges) if bits >> j & 1}


def replay():
    safe = check_host()
    possible = {}
    adjacent = {}
    for colour in range(16):
        edges = (BARE | selected(colour, LINK)) - {(p, v)}
        old = subsets(range(v), edges)
        assert set(old) <= safe
        tops = [s for s in old if s.bit_count() == 7]
        stars = [s for s in old if all(s & t for t in tops)]
        adjacent[colour] = any(not s & t for s, t in combinations(stars, 2))
        if colour in DECK:
            check_alternating(colour, edges, old, tops, stars)
        possible[colour] = []
        for spoke in range(16):
            red = BARE | selected(colour, LINK) | selected(spoke, SPOKES)
            blue = BARE | selected(15 ^ colour, LINK) | selected(15 ^ spoke, SPOKES)
            if not triangles(red) and not triangles(blue):
                possible[colour].append(spoke)
    assert sum(map(len, possible.values())) == 82
    stuck = [(c, s) for c in possible for s in possible[c]
             if not adjacent[c] and not adjacent[c ^ 15]]
    assert stuck == [(6, 3), (6, 12), (9, 3), (9, 12)]
    print('Good signings, signings without an adjacent replacement on either side',
          sum(map(len, possible.values())), stuck)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    replay()
