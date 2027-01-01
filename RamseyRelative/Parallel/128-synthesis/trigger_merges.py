"""Finite tests of TriggerMerges. All conflicts are frozen."""
from collections import Counter
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets
from recipient_swaps import blockers, extend

rng = Random(151)
stats = Counter()


def union(sets):
    return frozenset().union(*sets)


def trial(r, t, u, bad, b, limit):
    cap, d = len(r), len(r)-len(t)
    assert safe(t, bad) and safe(r, bad) and not r & t
    bs = {z: blockers(z, t, bad) for z in u}
    free = {z for z in u if not bs[z]}
    names = {z: set() for z in free}
    for x in t:
        w = blockers(x, u, bad)
        assert not w or frozenset.intersection(*w)
        star = [a for a in w if len(a) == 2 and a <= free]
        if len(star) > limit:
            z, = frozenset.intersection(*star)
            names[z].add(x)
    heavy = {z for z in free if len(names[z]) >= 3}
    stats['heavy'] += len(heavy)

    def active(block):
        return {z for z in u-heavy if (all(a & block for a in bs[z]) if bs[z]
                else names[z] & block)}

    reserved = {frozenset([x]): set() for x in t}
    while True:
        opts = [(x, y, z) for x, y in combinations(reserved, 2)
                if max(len(x), len(y)) < b for z in active(x) & active(y)]
        if not opts:
            break
        x, y, z = rng.choice(opts)
        assert z not in union(reserved.values())
        assert z not in active(t-(x | y))
        reserved[x | y] = reserved.pop(x) | reserved.pop(y) | {z}
        stats['free merges' if z in free else 'other merges'] += 1
    assigned = {}
    deficient = []
    for x, keep in reserved.items():
        assert len(keep) == len(x)-1 and keep <= active(x) and len(x) < 2*b
        extra = active(x)-keep if len(x) < b else set()
        if extra:
            assigned[x] = keep | {rng.choice(sorted(extra))}
        else:
            assigned[x] = keep
            if len(x) < b:
                deficient.append(x)
    assert len(union(assigned.values())) == sum(map(len, assigned.values()))
    assert len(union(active(x) for x in deficient)) == sum(len(x)-1 for x in deficient)
    for subset in subsets(deficient):
        drop = union(subset)
        a = extend(t-drop, r, bad) & u
        uncharged = (a & free)-heavy-union(active(x) for x in subset)
        edges = {w & uncharged for w in bad if len(w & uncharged) == 2 and w & t}
        assert len(edges) <= limit*len(drop)
        assert rank(uncharged, edges) <= d
        for z in (a-free)-union(active(x) for x in subset):
            x = next(x for x in subset if x & bs[z][0])
            other = next(w for w in bs[z] if not w & x)
            assert other & (drop-x)
        stats['samples'] += 1

    orig = {x: frozenset(sorted(x)[:len(assigned[x])]) for x in assigned}
    live = {x for x in orig if orig[x]}
    records = 0
    while True:
        arcs = set()
        for x in live:
            outside = union(assigned[y] for y in live-{x})
            links = [(i, w) for i in orig[x] for w in blockers(i, outside, bad) if len(w) == 2]
            rec = next(((i, j, v | w) for (i, v), (j, w) in combinations(links, 2)
                        if not v & w), None)
            if rec:
                i, j, ends = rec
                assert i != j
                remove = {x} | {y for y in live if assigned[y] & ends}
                assert len(remove) <= 5
                live -= remove
                records += 1
                break
            if links:
                z = min(frozenset.intersection(*(w for _, w in links)))
                arcs.add(e(x, next(y for y in live if z in assigned[y])))
        else:
            break
    stats['records'] += records
    # Independently check existence of the claimed separator by small subsets.
    for h in range(1, len(live)+1):
        for removed in subsets(live):
            if len(removed)*(h+1) > 2*len(live):
                break
            parts = [{x} for x in live-removed]
            for arc in arcs:
                if not arc & removed:
                    joined = set(union(w for w in parts if w & arc))
                    parts = [w for w in parts if not w & arc]+[joined]
            if all(len(w) <= h for w in parts):
                break
        assert len(removed)*(h+1) <= 2*len(live) and all(len(w) <= h for w in parts)
        for selection in subsets(range(len(parts))):
            keep = union(parts)
            chosen = union(parts[j] for j in selection)
            row = union(assigned[x] if x in chosen else orig[x] for x in keep)
            assert safe(row, bad)
            stats['cut rows'] += 1
    for chosen in subsets(live):
        if any(w & chosen and w-chosen for w in arcs):
            continue
        row = union(assigned[x] if x in chosen else orig[x] for x in live)
        assert safe(row, bad)
        stats['switches'] += 1
    return records, len(heavy)


def controls():
    # Two source tips linked via a reservation. Four private bare exchanges.
    t, u = frozenset(range(6)), frozenset(range(6, 12))
    r = u | frozenset(range(12, 16))
    edges = {e(i, i+6) for i in range(2, 6)}
    edges.update(e(i, 12+2*i+j) for i in (0, 1) for j in (0, 1))
    for tri in [(0, 1, 6), (0, 1, 7), (0, 8, 9), (1, 10, 11)]:
        edges.update(pairs(tri))
    bad = conflicts(t | r, edges)
    assert rank(t | r, bad) == len(r)
    assert trial(r, t, u, bad, 3, 1) == (1, 0)
    # Two private bare blockers per owner are reserved in the cleaning.
    for k in (2, 3):
        t = frozenset(range(k))
        u = frozenset(range(k, k+3))
        r = frozenset(range(k, k+3+2*k))
        edges = {e(k, k+1), e(k, k+2)}
        for i in t:
            edges.update(e(i, j) for j in u | {k+3+2*i, k+4+2*i})
        bad = conflicts(t | r, edges)
        assert rank(t | r, bad) == len(r)
        assert trial(r, t, u, bad, 2, 1)[1] == k-2


if __name__ == '__main__':
    controls()
    v = frozenset(range(10))
    for _ in range(180):
        edges = set()
        for a in pairs(v):
            if rng.random() < .45 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        bad = conflicts(v, edges)
        cap = rank(v, bad)
        r = rng.choice([x for x in subsets(v) if len(x) == cap and safe(x, bad)])
        t = extend(set(), v-r, bad)
        u = r
        while True:
            opts = [(a, b) for x in t for a in blockers(x, u, bad)
                    for b in blockers(x, u, bad) if not a & b]
            if not opts:
                break
            a, b = rng.choice(opts)
            u = u-a-b
        trial(r, t, u, bad, rng.randrange(1, 5), 1)
    print(dict(stats))
