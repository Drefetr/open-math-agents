"""Small checks for PooledReturns.md. Run with Python assertions enabled."""
from itertools import combinations, product
from boundary_gain import conflicts, points, subsets
from coupled_traces import records
from forced_shores import V, edges, neighbours, independent, subsets as sets_of_size


def check_batch():
    triangles = [t for t in sets_of_size(V, 3) if all(e in edges for e in sets_of_size(t, 2))]
    tops = [t for t in sets_of_size(V, 6) if all(not u <= t for u in triangles)]
    maximal = [t for k in range(13) for t in sets_of_size(V, k) if independent(t)
               and all(not independent(t | {x}) for x in V-t)]
    assert max(map(len, maximal)) == 3
    assert all(any(t.isdisjoint(i | {x}) for t in tops) for i in maximal for x in V)
    assert all(sum(e <= t for t in triangles) == 2 for e in edges)
    link = [e for e in edges if e <= neighbours(0)]
    assert all(e & {1, 8, 11} for e in link)
    assert [e for e in link if not e & {8, 11}] == [{1, 5}]
    for row in ({2, 5}, {8, 6}):
        assert independent(row) and all(t & row for t in tops if not t & {0, 1})

    # Contract each arm to its port. 18 arm ports followed by three centre points.
    private = [{6*i+2*s, 6*i+2*s+1, 18+s} for i in range(3) for s in range(3)]
    c = [8*i for i in range(3)]
    mixed = [{c[i], 6*i+2*((i+2) % 3), c[(i+1) % 3]} for i in range(3)] + [set(c)]
    port_edges = {frozenset(e) for t in private+mixed for e in combinations(t, 2)}
    port_edges.add(frozenset({18, 19}))  # edge 1,8 within the centre
    def clique(t):
        return all(frozenset(e) in port_edges for e in combinations(t, 2))
    assert not any(clique(t) for t in combinations(range(21), 4))
    actual = {frozenset(t) for t in combinations(range(21), 3) if clique(t)}
    assert actual == {frozenset(t) for t in private+mixed}
    assert all(x & y for x, y in combinations(mixed, 2))
    checked = 0
    # A mask marks the blocked arms with missing colour. Other ports
    # are ignored, allowing more possible selections.
    for mask in range(1 << 18):
        if any(all(mask >> i & 1 for i in t) for t in mixed):
            continue
        missing = sum(bool((mask >> (6*i)) & 63) for i in range(3))
        forced = {s for s in range(3) if any(
            (mask >> (6*i+2*s)) & 3 == 3 for i in range(3))}
        assert mask.bit_count() + missing <= 6*missing + (len(forced) == 3)
        checked += 1
    print(checked, "consistent blocked-arm masks")


def check_pool():
    v = 15
    pairs = list(map(sum, combinations(points(v), 2)))
    tested = 0
    for mask in range(63):
        graph = {p for i, p in enumerate(pairs) if mask >> i & 1}
        safe = {}
        for w in subsets(v):
            bans = conflicts(w, graph)
            safe[w] = {t for t in subsets(w) if all(t & f != f for f in bans)}
        cap = max(t.bit_count() for t in safe[v])
        supports = {t: [a for a, _ in records(t, graph, v)] for t in safe[v]}
        for z in subsets(v):
            if any(e & z == e for e in graph):
                continue
            for row in subsets(v ^ z):
                if any(e & row == e for e in graph):
                    continue
                # Two rows, one for the first point and one for the rest.
                rows = (row & -row, row ^ (row & -row))
                demands = [(t, sum(not (t & r) for r in rows),
                            sum(x for x in points(z & ~t) if t | x in safe[v]))
                           for t in safe[v] if cap-t.bit_count() < 2]
                for bought in subsets(v):
                    direct = all((bought & available).bit_count() >= h
                                 for t, h, available in demands if t in safe[v ^ bought])
                    cover = all(a & bought or (bought & available & ~a).bit_count() >= h
                                for t, h, available in demands for a in supports[t])
                    assert direct == cover
                    tested += 1
    print(tested, "pool and common deletion tests")


def check_fractional():
    count = 0
    for h in range(1, 6):
        for p in range(5):
            for units in product(range(5), repeat=4):
                compact = sum(min(a, p) for a in units) >= h*p
                full = all(sum(a for i, a in enumerate(units) if not (s >> i & 1))
                           >= max(0, h-s.bit_count())*p for s in range(16))
                assert compact == full
                count += 1
    print(count, "residual fractional tests")


if __name__ == "__main__":
    check_batch()
    check_pool()
    check_fractional()
