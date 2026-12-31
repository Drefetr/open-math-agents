"""Finite checks for SpreadRequests.md. No assumption of Ramsey extremality."""
from itertools import combinations
from cut_rewiring import edge, conflicts, powers, safe


def check(v, graph):
    v = frozenset(v)
    bad = conflicts(v, graph)
    feasible = set(safe(v, graph))
    cap = max(map(len, feasible))
    tops = [s for s in feasible if len(s) == cap]
    nbr = {x: {y for y in v if edge(x, y) in graph} for x in v}
    assert all(frozenset(nbr[x]) in feasible for x in v)
    price = {}
    for x in v:
        rows = [t-{x} for t in bad if x in t]
        price[x] = min(len(q) for q in powers(nbr[x]) if all(q & t for t in rows))
    transfers = matched = tests = 0
    for z in powers(v):
        high = v-z
        h = 1+max((price[x] for x in z), default=0)
        independent = lambda a: not any(e <= a for e in graph)
        alpha = max(len(t) for t in powers(z) if independent(t))
        assert all(len(nbr[x] & z) <= h+alpha for x in z)
        for p in powers(high)[1:]:
            links = {edge(x, y) for x, y in combinations(p, 2)
                     if y in nbr[x] or any(nbr[u] & nbr[y] & z for u in nbr[x] & z)}
            bill = sum(len(nbr[u] & p)*len(nbr[w] & p) for u, w in graph
                       if {u, w} <= z)
            assert len(links) <= bill+sum(e <= p for e in graph)
            denom = (cap+1)*len(p)+len(z)*(h+alpha)*cap**2
            choices = [a for a in powers(p) if not any(e <= a for e in links)]
            assert max(map(len, choices))*denom >= len(p)**2
            tests += 1
            for a in choices:
                row = frozenset().union(*(nbr[x] & z for x in a))
                assert row in feasible
                for x in a:
                    for u in row & nbr[x]:
                        if edge(x, u) in bad:
                            assert not (nbr[u] & row)
                # Test every compatible maximum. Existence is a separate
                # maximum-order argument and need not hold in a toy graph.
                for s in tops:
                    if not independent(row & s) or any(
                            not (nbr[u] & row) for u in row & s):
                        continue
                    assert (s & z) | a in feasible
                    transfers += 1
                    for subset in powers(a):
                        removed = (s & high) & subset.union(*(nbr[x] for x in subset))
                        assert (s-removed) | subset in feasible
                        assert len(removed) >= len(subset)
                    for exc in powers(s):
                        base = s-exc
                        a0 = {x for x in a-base if all(edge(x, i) not in bad for i in base)}
                        unused = set(a0)
                        left = set(base)
                        j = 0
                        for tri in sorted(bad, key=lambda t: sorted(t)):
                            if len(tri & left) == 2 and len(tri & unused) == 1:
                                assert tri & left & high
                                unused -= tri
                                left -= tri
                                j += 1
                        assert frozenset(unused | left) in feasible
                        assert 3*j >= len(a0)-len(exc)
                        matched += j
    return tests, transfers, matched


def leaf_return():
    # Two owners, one pair each. Cross edges are bare.
    v = set(range(10))
    g = {edge(i, j) for i in (2, 3) for j in (4, 5)}
    g.update(edge(i, j) for i in (0, 1) for j in (i+2, i+4))
    g.update(edge(i, i+4) for i in range(2, 6))
    bad = conflicts(v, g)
    top = {0, 1, 6, 7, 8, 9}
    assert top in safe(v, g) and not any(e <= top for e in g)
    for x in range(2, 6):
        remaining = v-{x, x+4}
        for t in safe(remaining, {e for e in g if e <= remaining}):
            assert not any(f <= (t | {x+4}) for f in bad)
            assert len(t) < len(top)


if __name__ == "__main__":
    g = {edge(i, j) for tri in [(0, 1, 2), (0, 1, 4), (2, 3, 5)]
         for i, j in combinations(tri, 2)}
    g.add(edge(4, 6))
    result = check(set(range(7)), g)
    assert all(result)
    print("Counts, compatible responses, matched triangles:", result)
    leaf_return()
    print("Leaf returns passed.")
