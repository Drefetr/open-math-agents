"""Local controls for ReverseBatches.md. No first-failure input assumed."""
from itertools import combinations, product
from cut_rewiring import edge, conflicts, powers
from witness_bundles import assign


def records(repeated):
    owners = {0, 1}
    starts = {2, 3, 4, 5}
    owner = {x: (x-2)//2 for x in starts}
    partner = {x: 6+(owner[x] if repeated else x-2) for x in starts}
    z = set(partner.values())
    extra = {x: x+8 for x in starts}
    top = owners | z | set(extra.values())
    base = starts | z
    g = set()
    for x in starts:
        i, p, w = owner[x], partner[x], extra[x]
        g.update({edge(i, p), edge(i, x), edge(x, p), edge(x, w)})
        if not repeated:
            # A second triangle sharing this start's own partner.
            g.add(edge(w, p))
    vertices = top | starts
    bad = conflicts(vertices, g)

    def safe(s):
        return not any(c <= s for c in bad)

    assert safe(top) and safe(base)
    assert max(len(s) for s in powers(vertices) if safe(s)) == len(top)
    assert all(not all(edge(i, j) in g for i, j in combinations(four, 2))
               for four in combinations(vertices, 4))
    for group in powers(owners):
        cost = min(len(d) for d in powers(base) if safe((base-d) | group))
        assert cost == (1 if repeated else 2)*len(group)
        if repeated:
            assert safe((base-{partner[x] for x in starts if owner[x] in group}) | group)
    offers = {}
    for r in powers(starts):
        rows = [c for c in bad if c <= r | (top-owners)]
        if repeated:
            rows = [c for c in rows if c.isdisjoint(z)]
        for payments in product(*rows):
            loss = len({owner[x] for x in r})*(2 if repeated else 1)
            assert len(set(payments)) >= len(r)-loss
        if r == starts:
            for i in owners:
                for slot in range(2):
                    offers[i, slot] = [c for c in rows if owner[next(iter(c & starts))] == i]
    chosen, _ = assign(offers, 2 if repeated else 3)
    assert chosen
    used = set()
    for (i, _), c in chosen.items():
        x, = c & starts
        first = {x, i, partner[x]}
        assert first in bad and c in bad and c-top == {x} and extra[x] in c
        resources = (first | c)-owners
        if repeated:
            assert c.isdisjoint(z)
            resources -= z
        assert used.isdisjoint(resources)
        used.update(resources)


def sparse_test():
    # All stars on a fixed bipartite top, with overlapping tip lists.
    # An owner test may use any maximal matching.
    top = set(range(6))
    outsiders = set(range(6, 15))
    edges = {edge(0, 3), edge(1, 4), edge(2, 5)}
    g = set(edges)
    for x in outsiders:
        for j in (x % 3, (x+1) % 3):
            g.update({edge(x, j), edge(x, j+3)})
    g.add(edge(0, 15))
    outsiders.add(15)
    bad = conflicts(top | outsiders, g)
    r = 3
    listed, dropped = {}, set()
    for i in top:
        tests = [c-{i} for c in bad if i in c and c & outsiders]
        used = set()
        count = 0
        for test in sorted(tests, key=lambda p: (len(p), sorted(p))):
            if used.isdisjoint(test):
                count += 1
                used.update(test)
        assert count < r and all(test & used for test in tests)
        dropped.update(used & outsiders)
        listed[i] = used & top
    mutual = {edge(i, j) for i in top for j in listed[i] if i in listed[j]}
    assert 15 in dropped and outsiders-dropped
    assert all(len(listed[i]) < r for i in top)
    for x in outsiders-dropped:
        blockers = [c-{x} for c in bad if x in c and c-{x} <= top]
        assert blockers and all(pair in mutual for pair in blockers)


if __name__ == "__main__":
    records(False)
    records(True)
    sparse_test()
    print("Exact maxima, distinct costs, common partners and sparse test passed.")
