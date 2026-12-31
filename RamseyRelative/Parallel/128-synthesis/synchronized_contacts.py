"""Finite controls for the synchronization lemma, not a search for failures."""
from itertools import combinations, product


def e(a, b):
    return frozenset((a, b))


def tips(graph, pair):
    a, b = pair
    return {x for p in graph if a in p for x in p-{a} if e(x, b) in graph}


def conflicts(graph):
    bad = set()
    for pair in graph:
        third = tips(graph, pair)
        if third:
            bad.update(pair | {x} for x in third)
        else:
            bad.add(pair)
    return bad


def chain(m):
    # The outside contact z_i y_i is initially blocked by z_(i-1).
    # The spoke a_i w_i will force removal of y_i w_i during synchronization.
    rec = [tuple(range(6*i, 6*i+6)) for i in range(m)]
    f, g, h, sets = set(), set(), set(), []
    for i, (a, y, z, q, v, w) in enumerate(rec):
        f.update([e(a, z), e(a, w)])
        tri = {e(y, w), e(v, w), e(y, v)}
        h.update(tri)
        g.update(tri | {e(a, y), e(a, q), e(y, q), e(y, z)})
        if i:
            old_z = rec[i-1][2]
            f.add(e(old_z, z))
            h.add(e(old_z, y))
            g.add(e(old_z, y))
        else:
            h.add(e(y, z))
        sets.append({a, y, q, v})
        if i+1 < m:
            sets[-1].update(rec[i+1][1:3])
    h |= f
    bad = conflicts(h)
    assert all(not tips(h, p) for p in f)
    for i, (a, y, z, q, v, w) in enumerate(rec):
        assert not any(p <= sets[i] for p in bad)
        assert frozenset((a, y, q)) in conflicts(g)
        assert all(not any(p <= sets[i] & s for p in conflicts(g)) for s in sets[:i])
        deleted = {x for r in rec[:i] for x in r[:4]}
        stage = {p for p in h if not p & deleted} | {e(y, z)}
        assert not any(p <= sets[i] for p in conflicts(stage))
        assert z in tips(stage, e(a, y))
        if i:
            assert e(y, z) not in h and rec[i-1][2] in tips(h, e(y, z))
            assert not tips(stage, e(y, z))
    return rec, f, h, sets


def synchronize(m, t):
    rec, f, h, sets = chain(m)
    # Use the actual interference counts for this chain.
    later = [{j for j in range(i+1, m) if rec[j][1] in s and
              s & {rec[j][0], rec[j][2]}} for i, s in enumerate(sets)]
    k = 1+max(map(len, later))//(t+1)
    colors = {}
    for i in reversed(range(m)):
        colors[i] = next(col for col in range(k)
                         if sum(colors[j] == col for j in later[i]) <= t)
    chosen = max(({i for i in colors if colors[i] == col} for col in range(k)), key=len)
    assert len(chosen)*k >= m
    u = {i: sets[i]-{rec[j][1] for j in chosen & later[i]} for i in chosen}
    red = {rec[i][1] for i in chosen}
    options = {e(rec[i][1], rec[i][j]) for i in chosen for j in (0, 2)}
    minus = h-options
    cut = {e(a, z) for pair in options for z in tips(minus, pair)
           for a in pair if (a in red) != (z in red)}
    raw = minus-cut
    cleanup = {p for p in raw if not tips(raw, p) and tips(h, p)}
    base = raw-cleanup
    assert all(not tips(base, pair) for pair in options)
    assert all(p in base for p in f if len(p & red) != 1)
    for i in chosen:
        a, y, z, q, v, w = rec[i]
        assert len(sets[i]-u[i]) <= t and {a, y, q} <= u[i]
        assert e(y, v) in cleanup and e(a, z) in base
    for bits in product((False, True), repeat=len(chosen)):
        switched = dict(zip(sorted(chosen), bits))
        extra = {e(rec[i][1], rec[i][0 if switched[i] else 2]) for i in chosen}
        graph = base | extra
        bad = conflicts(graph)
        assert extra <= bad and f & base <= bad
        for i in chosen:
            a, y, z, q, v, w = rec[i]
            assert {p for p in bad if p <= u[i]} == ({e(a, y)} if switched[i] else set())
            if not switched[i]:
                assert tips(graph, e(a, y)) == {z}
        assert all(any(edge <= p for edge in (h & options) | cut)
                   for p in conflicts(h)-bad)
    return 2**len(chosen)


if __name__ == "__main__":
    for p in range(1, 65):
        for b in range(2*p, 8*p+1):
            upper = (b-1)//3+p
            assert upper < b and (b < 6*p or 2*upper < b)
    total = sum(synchronize(m, t) for m in (2, 4, 7) for t in (0, 1))
    print("Verified", total, "switch assignments across the chain controls")
