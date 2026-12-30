"""Local checks for TipRelease.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations, product
from boundary_gain import points, subsets, conflicts
from inductive_returns import feasible, pins, octa


@lru_cache(None)
def certificates(v, graph):
    es, triangles, active, ok = feasible(v.bit_length(), graph)
    options = []
    for chosen in subsets((1 << len(es))-1):
        incident = bare = 0
        for i, e in enumerate(es):
            if chosen >> i & 1:
                incident |= e
        bare = chosen
        for tri in triangles:
            if chosen & tri == tri:
                bare &= ~tri
        if all(tri & bare or tri & chosen == tri for tri in triangles):
            options.append((incident, bare))
    return es, active, ok, options


def check(v, graph):
    bans = conflicts(v, graph)
    safe = [a for a in subsets(v) if not any(f & a == f for f in bans)]
    records = [(f ^ x, f) for f in bans for x in points(f)]
    possible = {}
    for a in safe:
        for p in subsets(v ^ a):
            # All pins supplied from a, ignoring single-point blockers here.
            pool = frozenset(e for e in graph if e & p == e)
            es, active, ok, _ = certificates(p, pool)
            forced = sum(1 << i for i, e in enumerate(es)
                         if any(e | x in bans for x in points(a)))
            if forced & active not in ok:
                records.append((a, p | a))
            available = all(not any(f & (a | x) == f for f in bans) for x in points(p))
            possible[a, p] = available and (forced & active in ok)
    for (a, p), answer in possible.items():
        keep = a | p
        graph0 = frozenset(e for e in graph if e & keep == e)
        es, _, _, opts = certificates(keep, graph0)
        old_bare = sum(1 << i for i, e in enumerate(es) if e in bans)
        direct = any(not a & incident and bare & old_bare == old_bare for incident, bare in opts)
        assert direct == answer
        assert answer == (not any(d & a == d and b & keep == b for d, b in records))
        if answer:
            assert all(possible[a ^ x, p | x] for x in points(a))
    return len(possible)


def test_rows():
    # A sign is a pair of Boolean indicators. Check each mixed triangle row.
    for fixed, left, right in product((-1, 0, 1), repeat=3):
        if fixed:
            result = -fixed in (left, right)
        else:
            result = ((left == 1) == (right == -1) and
                      (left == -1) == (right == 1))
        assert result == ((1 in (fixed, left, right)) == (-1 in (fixed, left, right)))


def octahedron():
    es, _, _, ok = feasible(6, octa)
    mask = sum(1 << i for i, e in enumerate(es) if e in pins)
    assert mask not in ok
    for x in points(63):
        es, _, _, ok = feasible(6, {e for e in octa if not e & x})
        assert sum(1 << i for i, e in enumerate(es) if e in pins) in ok


if __name__ == "__main__":
    test_rows()
    octahedron()
    edges = list(map(sum, combinations(points(31), 2)))
    graphs = cases = 0
    for m in range(1 << len(edges)):
        g = {e for i, e in enumerate(edges) if m >> i & 1}
        if any(sum(e & x == e for e in g) == 6 for x in map(sum, combinations(points(31), 4))):
            continue
        graphs += 1
        cases += check(31, g)
    print(graphs, "graphs,", cases, "isolation choices")
