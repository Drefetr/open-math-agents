"""Finite checks of RecipientSwaps. All forbidden cliques stay frozen."""
from collections import Counter
from random import Random
from record_splits import e, pairs, subsets, rank, conflicts, safe

rng = Random(151)
stats = Counter()


def blockers(x, f, bad):
    return [a-{x} for a in bad if x in a and a-{x} <= f]


def extend(t, r, bad):
    return max((b for b in subsets(r) if safe(t | b, bad)), key=len)


def aux(t, r, bad, centre):
    edges = set()
    free = set()
    for x in r:
        bs = blockers(x, t, bad)
        if not bs:
            free.add(x)
            continue
        for u in rng.choice(bs):
            avoiding = [a for a in bs if u not in a]
            if avoiding:
                edges.update(e(u, v) for v in rng.choice(avoiding))
            else:
                for v, c in centre.items():
                    if c == x and v != u:
                        stats['centre restrictions'] += 1
                        edges.add(e(u, v))
    return edges, free


def cube(t, chosen, bad, name):
    assert len(set(chosen.values())) == len(chosen)
    stats[name] += len(chosen)
    for a in subsets(chosen):
        assert safe((t-a) | {chosen[i] for i in a}, bad)
        stats['sublist checks'] += 1


def check(r, t, bad):
    c, d = len(r), len(r)-len(t)
    h = max(0, max(c-len(extend(y, r, bad))-len(y)-d for y in subsets(t)))
    assert h >= 0
    u = r
    while True:
        allpairs = [(a, b) for x in t for a in blockers(x, u, bad)
                    for b in blockers(x, u, bad) if not a & b]
        if not allpairs:
            break
        a, b = rng.choice(allpairs)
        u = u-a-b
    assert len(r-u) <= 4*(h+d)
    centre = {}
    for x in t:
        bs = blockers(x, u, bad)
        if bs:
            centre[x] = rng.choice(sorted(frozenset.intersection(*bs)))
    edges, free = aux(t, u, bad, centre)
    assert len(edges) <= 6*c
    for z in subsets(t):
        if not safe(z, edges):
            continue
        b = extend(t-z, r, bad) & u
        assert len(b) >= len(z)-h-len(r-u)
        first = {}
        for x in b-free:
            options = [v for v in z if safe((t-{v}) | {x}, bad)]
            assert options
            trigger = rng.choice(options)
            assert all(centre.get(v) != x or v == trigger for v in z)
            first[trigger] = x
        assert len(first) >= len(b-free)-d
        cube(t, first, bad, 'individual')
        assigned = {v: centre[v] for v in z if blockers(v, b & free, bad)}
        assert set(assigned.values()) <= b & free
        mult = Counter(assigned.values())
        second = {v: x for v, x in assigned.items() if mult[x] == 1}
        cube(t, second, bad, 'joint')
        assert len(second) >= 2*len(b & free)-2*d-len(z)
        assert 3*max(len(first), len(second)) >= len(z)-10*h-12*d
    # Reverse direction, now r is the exact source.
    slots = {s: {v for v in t if safe((r-{s}) | {v}, bad)} for s in r}
    assert all(len(v) <= 2 for v in slots.values())
    missing = {s for s in r if not slots[s]}
    graph, avail = aux(r, t, bad, {})
    assert not avail and len(graph) <= 4*len(t)
    for z in subsets(missing):
        if safe(z, graph):
            assert not extend(r-z, t, bad)
            stats['complete omissions'] += 1


def main():
    # A triangle. The two points of r individually accompany t but
    # their simultaneous return requires the unique tip to be removed.
    check(frozenset([0, 1]), frozenset([2]), {frozenset(range(3))})
    # Independent simultaneous swaps along a matching.
    check(frozenset(range(4)), frozenset(range(4, 8)),
          {e(i, i+4) for i in range(4)})
    # One nonfree entrant covers a mixed triangle tipped at another slot.
    # Removing its own trigger alone cannot license both entrants.
    tri = frozenset([0, 1, 3])
    f = {tri, e(0, 2), e(1, 4)}
    assert not safe({0, 1, 3}, f)
    assert e(2, 3) in aux({2, 3, 4}, {0, 1}, f, {3: 0})[0]
    for _ in range(400):
        v = set(range(9))
        edges = set()
        for a in pairs(v):
            if rng.random() < .37:
                try:
                    conflicts(v, edges | {a})
                except AssertionError:
                    continue
                edges.add(a)
        bad = conflicts(v, edges)
        c = rank(v, bad)
        r = rng.choice([s for s in subsets(v) if len(s) == c and safe(s, bad)])
        t = extend(set(), v-r, bad)
        check(r, t, bad)
    assert stats['individual'] and stats['joint'] and stats['centre restrictions']
    print(dict(stats))


if __name__ == '__main__':
    main()
