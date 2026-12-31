"""Finite checks for TwoPositions.md, using only the standard library."""
from itertools import combinations


def edge(x, y):
    return frozenset((x, y))


def conflicts(v, e):
    triangles = {frozenset(t) for t in combinations(v, 3)
                 if all(edge(x, y) in e for x, y in combinations(t, 2))}
    assert not any(all(edge(x, y) in e for x, y in combinations(t, 2))
                   for t in combinations(v, 4))
    return triangles | {p for p in e if not any(p <= t for t in triangles)}


def safe_sets(v, e):
    bad = conflicts(v, e)
    sets = [frozenset()]
    for x in sorted(v):
        through = [p for p in bad if x in p]
        sets += [s | {x} for s in sets if not any(p-{x} <= s for p in through)]
    return sets


def install(v, e, pivots, doubled, paid, layers, h, cap):
    old_safe = set(safe_sets(v, e))
    assert max(map(len, old_safe)) == cap
    for s in old_safe:
        assert cap-len(s) >= len(s & doubled) + sum(h[i]-1 for i in pivots & s)
    left = v-pivots-paid
    proj = {x: x for x in left}
    proj.update({100+x: x for x in doubled-paid})
    new = set(proj)
    edges = {edge(x, y) for x, y in combinations(new, 2)
             if edge(proj[x], proj[y]) in e}
    seen = {}
    for group, entries in enumerate(layers):
        m = len(entries)
        n, labels = {1: (2, [0]), 2: (5, [0, 2]), 3: (8, [0, 2, 5])}[m]
        sites = {a: 200+10*group+a for a in range(n) if a not in labels}
        steps = {1, n-1} | ({4} if n == 8 else set())
        for a, site in sites.items():
            seen[site] = set()
            for b, (i, losses) in zip(labels, entries):
                if abs(a-b) in steps:
                    seen[site].add((group, b, i))
                    edges.update(edge(site, y) for y in proj
                                 if edge(i, proj[y]) in e and proj[y] not in losses)
            edges.update(edge(site, z) for c, z in sites.items() if abs(a-c) in steps)
            new.add(site)
    out = safe_sets(new, edges)
    for s in out:
        u = frozenset(proj[x] for x in s if x in proj)
        active = set().union(*(seen[x] for x in s if x in seen))
        insert = {i for _, _, i in active}
        assert len(s-set(proj)) <= len(active)
        assert u in old_safe
        assert any((u-drop) | insert in old_safe for drop in
                   combinations_as_sets(u-doubled, sum(h[i] for i in insert)-len(active)))
        assert len(s) <= cap
    return len(new)-len(v), len(out)


def combinations_as_sets(v, b):
    return (set(t) for r in range(b+1) for t in combinations(v, r))


def ownership():
    # Check the two-group characterization directly, without using orientation.
    from itertools import product
    fixtures = [
        ([(0, 1), (0, 1)], set(), set()),
        ([(0, 1), (1, 2), (2, 0)], set(), {edge(0, 1)}),
        ([(0, 1), (1, 2), (1, 3), (0, 1, 2)], set(), set()),
        ([(0, 1), (1, 2), (2, 3), (0, 3)], {1}, set()),
    ]
    for users, protected, clashes in fixtures:
        for keep in combinations_as_sets(set(range(len(users))), len(users)):
            by_label = [{v for v in keep if x in users[v]} for x in range(4)]
            predicted = not (keep & protected) and all(len(users[v]) == 2 for v in keep)
            predicted = predicted and all(len(a) <= 2 and a not in clashes for a in by_label)
            opts = []
            for a in by_label:
                choices = (a-protected) | {None}
                opts.append([(p, q) for p, q in product(choices, repeat=2)
                             if (p is None or p != q) and edge(p, q) not in clashes])
            possible = any(all(sum(losses[x][j] != v for x in users[v]) <= 1
                               for j in (0, 1) for v in keep)
                           for losses in product(*opts))
            assert possible == predicted


def checks():
    ownership()
    # A doubled neighbour, two shared bare contacts, a marked link edge.
    e = {edge(i, 3+2*i+j) for i in range(3) for j in range(2)}
    e |= {edge(i, x) for i in (0, 1) for x in (9, 10)}
    e |= {edge(0, 2), edge(0, 11), edge(0, 12), edge(11, 12)}
    layers = [[(0, {9}), (1, {10})], [(0, {10}), (1, {9})]]
    gain, count = install(set(range(13)), e, {0, 1}, {2}, set(), layers,
                          {0: 2, 1: 2}, 10)
    assert gain == 5
    # Shared payment control at width three.
    e = {edge(i, 3+2*i+j) for i in range(3) for j in range(2)}
    e |= {edge(i, x) for i in range(3) for x in (9, 10, 11)}
    gain, n = install(set(range(12)), e, {0, 1, 2}, set(), {9, 10, 11},
                      [[(i, set()) for i in range(3)]]*2, dict.fromkeys(range(3), 2), 9)
    assert gain == 4
    # A multiplicity-three label with nested losses.
    gain, m = install(set(range(4)), {edge(0, i) for i in (1, 2, 3)}, {0},
                      set(), set(), [[(0, set(range(1, i+1)))] for i in range(3)],
                      {0: 3}, 3)
    assert gain == 2
    print("Verified safe selections:", count, n, m)


if __name__ == "__main__":
    checks()
