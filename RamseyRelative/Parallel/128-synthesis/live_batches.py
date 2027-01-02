"""Finite checks for LiveBatches. Rebuild forbidden sets in each host."""
from shared_diamond_payments import forbidden, safe, sets


def book(rows):
    base = set(range(2 * len(rows)))
    vertices = base.union(*rows)
    assert not base.intersection(set().union(*rows))
    edges = set()
    for i, row in enumerate(rows):
        a, b = 2*i, 2*i+1
        edges.add(frozenset((a, b)))
        edges.update(frozenset((t, v)) for t in row for v in (a, b))
    return vertices, edges, base


def supports(v, e, t):
    return {p: {x for x in v-p if all({x, y} in e for y in p)}
            for p in e if p <= t}


def probe():
    v, e, base = book([{10}, {11}, {12}, {10, 12}])
    probe_set = {10, 12, 2}  # also hits the sole tip of the surviving 11-spoke
    old = forbidden(v, e)
    new = forbidden(v-probe_set, e)
    count = 0
    for t in sets(v-probe_set):
        unique = set().union(*(u for u in supports(v, e, t).values()
                               if len(u) == 1))
        if len(unique) >= 2:
            assert unique & probe_set
            count += 1
        if safe(t, new):
            assert safe(t, old) and not unique & probe_set and len(unique) < 2
    assert count and safe(base, old) and not safe(base-probe_set, new)


def trials(spare):
    p, z, x, y, w, r = range(20, 26)
    v, e, t = book([{p, z}, {p, x}, {p, x}, {p, x}, {p, y},
                    {z, y}, {w if spare else z, y}])
    v.add(r)
    e.add(frozenset((r, 8)))  # bare, even though 8 occurs in a triangle
    protected = {0, 1}
    k = {p, z} | protected
    old = supports(v, e, t)
    current = supports(v-{p}, e, t)
    assert safe(t, forbidden(v-{p}, e))
    assert all(len(u) >= 2 for u in old.values())
    charged = set()
    for candidate in (x, y, r):
        sole = [pair for pair, u in current.items() if u == {candidate}]
        assert all(pair-protected for pair in sole)
        if len(sole) >= 2:
            expose = sole[:2]
        else:
            trial = t-{min(pair-protected) for pair in sole}
            assert protected <= trial and safe(trial, forbidden(v-{p, candidate}, e))
            if candidate == r:
                assert 8 in trial and {8, r} in forbidden(v, e)
                continue
            assert candidate == y and len(t-trial) == 1
            matching = [pair for pair, tips in old.items()
                        if pair <= trial-k and y in tips]
            assert len(matching) == 2
            free = [pair for pair in matching if old[pair]-k-{y}]
            if free:
                assert spare and old[free[0]] == {y, w}
                assert len(k | free[0] | {y, w}) == 8
                continue
            expose = matching
        for pair in expose:
            assert pair not in charged and old[pair]-k == {candidate}
            charged.add(pair)
    assert len(charged) == (2 if spare else 4)
    after = v-(k-t)
    for extra in sets(after-t):
        tips = supports(after-extra, e, t)
        assert all(len(tips[pair]) <= 1 for pair in charged)


def reserves():
    # One secondary edge loses its last support when another label leaves.
    p, y, z, w = range(10, 14)
    v, e, base = book([{p, z}, {p, y}, {p, z}, {y, w}])
    v |= {8, 9}
    e.update(frozenset((y, i)) for i in (8, 9))
    t = (base | {8, 9}) - {2}
    assert safe(base, forbidden(v-{p}, e))
    assert not safe(base, forbidden(v-{p, y}, e))
    assert safe(t, forbidden(v-{p, y}, e))
    fs = forbidden(v, e)
    for u in sets(v):
        if safe(u, fs):
            assert len(t-u) >= 2*len(u & {p, y})


if __name__ == "__main__":
    probe()
    trials(False)
    trials(True)
    reserves()
    print("LiveBatches: probe, protected trials, stall charges and omissions passed.")
