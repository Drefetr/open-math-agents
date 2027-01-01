"""Small finite checks for HeavyContacts. No Ramsey endpoint search."""
from itertools import combinations, product
from random import Random

from record_splits import e, safe, conflicts
from packet_blocks import column_graph, template, private


def frequency():
    rng = Random(413)
    labels = set(range(8))
    # Bare pair and triangle. Each trial uses a single fixed default setting.
    bad = {e(0, 1), frozenset({2, 3, 4})}
    counts = [0, 0]
    for _ in range(100):
        lists = [set(rng.sample(sorted(labels), rng.randint(0, 8))) for i in range(5)]
        heavy = {i for i, users in enumerate(lists) if len(users) >= 4}
        failures = sum(not safe({i for i, users in enumerate(lists)
                                 if users.intersection(request)}, bad)
                       for request in product(labels, repeat=3))
        if not safe(heavy, bad):
            assert failures >= 4**3
            counts[0] += 1
        if failures < 4**3:
            assert safe(heavy, bad)
            counts[1] += 1
    assert min(counts) > 0
    print("Frequency trials, unsafe heavy union and low failure:", counts)


def mixed():
    base, top, assigned = column_graph()
    x = 8
    labels = set(range(8))
    pe, contact = private(labels | {x}, 2)
    base |= pe
    tips = {}
    for i in range(3):
        tri = [("shared", i, j) for j in range(3)]
        base.update(e(a, b) for a, b in combinations(tri, 2))
        tips[i] = {a for a in labels if a % 3 != i}
        base.update(e(a, b) for a in tips[i] for b in tri[:2])
        top.update(tri[1:])
    v = set().union(*base)
    original = conflicts(v, base)
    assert safe(top | labels | {x}, original)
    deleted = {x, next(iter(assigned[x]))} | {
        y for y in contact if y[0] == "z" or y[1] == x}
    h = v-deleted
    hg = {a for a in base if a <= h}
    bad = conflicts(h, hg)
    assert all(any(w <= a-{x} for w in bad)
               for a in original if a <= h | {x})
    fixed = {i: set(assigned[i]) | {p for p in contact if p in h and
                                    e(i, p) in hg} for i in labels}
    assert all(not fixed[i] & fixed[j] for i, j in combinations(labels, 2))
    z = {("shared", j, 0) for j in tips}
    assert safe(z, bad)
    req, graph = template()
    sites = {}
    out = {w for w in hg if w <= h-z-labels}
    for group in (0, 1):
        names = {i: ("site", group, i) for i in req}
        out.update(e(names[i], names[j]) for i, j in graph)
        for i, r in req.items():
            wanted = sites[names[i]] = {4*group+j for j in r}
            active = [j for j, users in tips.items() if wanted & users]
            assert len(active) >= 2
            row = set().union(*(fixed[a] for a in wanted))
            for bits in product((0, 1), repeat=len(active)):
                full = row | {("shared", j, b) for j, b in zip(active, bits)}
                assert safe(full, bad)
                for j, b in zip(active, bits):
                    u = ("shared", j, b)
                    assert not any(e(u, w) in hg for w in full-{u})
            out.update(e(names[i], w) for w in row)
    final = conflicts((h-z-labels) | sites.keys(), out)
    assert all(w in final for w in out if w <= sites.keys())
    for w in bad:
        if w & z:
            continue
        if not w & labels:
            assert w in final
        for s, wanted in sites.items():
            if w & wanted:
                assert (w-wanted) | {s} in final
    print("Mixed opening, settings and projection passed")


def count():
    rng = Random(892)
    # Build disjoint-row edges only, then certify the independent-set
    # lower bound directly with the larger side of a type.
    for _ in range(100):
        n = rng.randint(8, 60)
        rows = []
        for i in range(n):
            types = {0, 1, 2}-{rng.randrange(3)}
            if rng.randrange(2):
                types = {0, 1, 2}
            rows.append({(j, rng.randrange(2)) for j in types})
        edges = {e(i, j) for i, j in combinations(range(n), 2)
                 if not rows[i] & rows[j]}
        best = max(({i for i, row in enumerate(rows) if (j, b) in row}
                    for j in range(3) for b in range(2)), key=len)
        assert safe(best, edges) and n <= 3*len(best)
    print("Three shared types, site count passed")


if __name__ == "__main__":
    frequency()
    mixed()
    count()
