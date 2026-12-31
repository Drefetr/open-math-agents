"""Small deterministic regressions for SparseRequests.md."""
from itertools import combinations, product
from fractions import Fraction
from random import Random


def pairs(vertices):
    return combinations(sorted(vertices), 2)


def subsets(vertices):
    vertices = sorted(vertices)
    for n in range(len(vertices)+1):
        for s in combinations(vertices, n):
            yield frozenset(s)


def independent(s, edges):
    return all(e not in edges for e in pairs(s))


def check(rows, edges):
    assert all(rows[x].isdisjoint(rows[y]) for x, y in edges)
    assert all(not {(x, y), (y, z), (x, z)} <= edges
               for x, y, z in combinations(sorted(rows), 3))
    for j in subsets(rows):
        if independent(j, edges):
            assert len(set().union(*(rows[x] for x in j))) >= len(j)


def assignments():
    # Two pentagons. Use small parameters with slack checked directly.
    rng = Random(151)
    edges = {tuple(sorted((a+i, a+(i+1)%5))) for a in (0, 5) for i in range(5)}
    labels = set(range(24))
    forbidden = {(i, i+1) for i in range(0, 24, 2)}
    for trial in range(12):
        rows = {}
        for site in range(10):
            available = labels.copy()
            for earlier, row in rows.items():
                if (earlier, site) in edges:
                    available -= row
            row = set()
            for _ in range(3):
                x = rng.choice(sorted(available))
                row.add(x)
                available -= {x, x ^ 1}
            assert independent(row, forbidden)
            rows[site] = row
        check(rows, edges)


def thinning():
    # Unequal request sizes on a three-site path.
    rows = {0: {0}, 1: {1, 2}, 2: {0, 3}}
    edges = {(0, 1), (1, 2)}
    check(rows, edges)
    for p in (Fraction(1, 2), Fraction(1, 3)):
        sites = contacts = labels = 0
        for bits in product((0, 1), repeat=5):
            prob = p**sum(bits)*(1-p)**(5-sum(bits))
            kept = {x for x in range(4) if bits[x]}
            live = {x for x, row in rows.items() if row <= kept and (x or bits[4])}
            e = sum({x, y} <= live for x, y in edges)
            assert len(live)-e <= len(kept)
            sites += prob*len(live)
            contacts += prob*e
            labels += prob*len(kept)
        assert (sites, contacts, labels) == (3*p**2, 2*p**4, 4*p)


def paths():
    # 0 and 1 share two neighbours. A used pair can still have a path.
    verts = set(range(11))
    links = [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (3, 7),
             (4, 6), (5, 7), (6, 7), (1, 8), (8, 9), (9, 2), (0, 10), (10, 7)]
    adj = {x: {v for u, v in links if u == x} | {u for u, v in links if v == x}
           for x in verts}
    labels = set(range(4))
    options = [(e, {a, b}) for e in pairs(labels)
               for a in adj[e[0]] for b in adj[e[1]] if a == b or a in adj[b]]
    rng = Random(23)
    for trial in range(20):
        rng.shuffle(options)
        used, paid = set(), set()
        for e, interior in options:
            if e not in used and paid.isdisjoint(interior):
                used.add(e)
                paid.update(interior)
        for i, j in set(pairs(labels))-used:
            a, b = adj[i]-paid, adj[j]-paid
            assert a.isdisjoint(b) and all(adj[x].isdisjoint(b) for x in a)


if __name__ == "__main__":
    assignments()
    thinning()
    paths()
    print("Sparse assignments, mixed request thinning and maximal path packings passed.")
