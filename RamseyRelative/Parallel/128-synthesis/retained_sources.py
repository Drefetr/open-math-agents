"""Finite checks for RetainedSources.md. No extremal enumeration."""
from itertools import combinations, permutations, product
from cut_rewiring import edge, conflicts, powers, safe
from far_schedules import run
from private_cuts import graph


def joint(v, e, p, j, pairs, a):
    n, _, marks = graph(v, e)
    bad = conflicts(v, e)
    pts = {x for x, y in pairs}
    assert a <= p and not p & j and not pts & (p | j)
    assert len(pts) == len(pairs) == len({y for _, y in pairs}) and all(y in j for _, y in pairs)
    assert all(not n[x] & (j | pts) for x in j)
    assert all(not c <= p | j for c in bad)
    ground = v - p - j - pts
    gated = {edge(x, y) for x in p-a for y in j if y in n[x]}
    assert gated <= marks
    returns = {c & ground for c in bad if c & a}
    paths = set()

    def record(walk):
        legs = {edge(x, y) for x, y in zip(walk, walk[1:])}
        if not legs <= e:
            return
        tips = [n[x] & n[y] for x, y in legs & gated]
        assert all(t and t <= ground for t in tips)
        for witnesses in product(*tips):
            paths.add(frozenset(ground.intersection(walk) | set(witnesses)))

    for x, y in pairs:
        for k in (1, 2):
            for interior in permutations(v-a-{x, y}, k):
                record((x, *interior, y))
    for (x, y), (z, t) in combinations(pairs, 2):
        if z in n[x]:
            for w in v-a-{y, t}:
                record((y, w, t))
    assert all(len(c) <= 2 for c in paths | returns)
    return ground, paths, returns, gated


def check(v, e, p, j, pairs, a, verify=True):
    ground, paths, returns, gated = joint(v, e, p, j, pairs, a)
    old = set(safe(v, e))
    wins = 0
    for cut in powers(ground):
        rem = v-a-cut
        kept = {b for b in e if b <= rem}
        marked = graph(rem, kept)[2]
        out = kept-(gated-marked)
        assert all(t in old for t in safe(rem, out))
        possible = all(c & cut for c in paths)
        for order in permutations(pairs):
            assert run(rem, out, order, verify) == possible
        cleared = all(not c & a or bool(c & cut) for c in conflicts(v, e))
        assert cleared == all(c & cut for c in returns)
        if cleared:
            assert all(t | a in old for t in safe(rem, out))
            wins += possible
    return paths, returns, wins


def arbitrary(v, e, pairs, a):
    """Section 4, generating witnesses before deleting any further point."""
    bad = conflicts(v, e)
    original = set(safe(v, e))
    ground = v-a-set().union(*map(set, pairs))
    witnesses = {edge(x, y): [c for c in bad if not c & a and {x, y} <= c]
                 for x, y in combinations(v-a, 2)}
    records = set()

    def record(legs):
        for choice in product(*(witnesses[edge(*leg)] for leg in legs)):
            records.add(frozenset().union(*choice) & ground)

    for x, y in pairs:
        for k in range(3):
            for mid in permutations(v-a-{x, y}, k):
                record(list(zip((x,)+mid, mid+(y,))))
    for p, q in combinations(pairs, 2):
        for (x, y), (z, t) in product(permutations(p), permutations(q)):
            record([(x, z), (y, t)])
            for w in v-a-{y, t}:
                record([(x, z), (y, w), (w, t)])
    for triple in combinations(pairs, 3):
        for (x, y), (z, t), (b, c) in product(*map(permutations, triple)):
            record([(y, z), (t, b), (c, x)])
    assert all(len(c) <= 5 for c in records)
    for cut in powers(ground):
        rem = v-a-cut
        kept = {p for p in e if p <= rem}
        out = graph(rem, kept)[2] | (kept & bad)
        assert set(safe(rem, out)) == {t for t in original if t <= rem}
        expected = all(c & cut for c in records)
        assert all(run(rem, out, order) == expected for order in permutations(pairs))
    return records


def general_controls():
    # A path of three supported edges with three different external tips.
    e = {edge(x, y) for i in range(3) for x, y in
         [(i, i+1), (i, i+4), (i+1, i+4)]}
    assert arbitrary(set(range(7)), e, [(0, 3)], set()) == {frozenset({1, 2, 4, 5, 6})}
    # Each alternating step has its own tip. Removing one clears the triple.
    e = {edge(x, y) for i, (l, r) in enumerate([(1, 2), (3, 4), (5, 0)])
         for x, y in [(l, r), (l, i+6), (r, i+6)]}
    pairs = [(0, 1), (2, 3), (4, 5)]
    assert arbitrary(set(range(9)), e, pairs, set()) == {frozenset({6, 7, 8})}
    assert not arbitrary(set(range(9)), e, pairs, {8})
    # A direct matched edge may disappear when its last tip is gone.
    assert arbitrary(set(range(9)), e, [(1, 2), (3, 4)], set()) == {
        frozenset({6}), frozenset({7})}


def fan(m):
    v = set(range(4*m+1))
    p, j = set(range(m)), set(range(m, 2*m))
    pairs = [(i+2*m, i+m) for i in p]
    y = 4*m
    e = {edge(x, z) for i in p for x, z in
         [(i, i+2*m), (i, i+m), (i, y), (i+m, y), (i+m, i+3*m)]}
    assert not run(v-{y}, {b for b in e if y not in b}, pairs)
    paths, _, wins = check(v, e, p, j, pairs, set(), m < 3)
    assert paths == {frozenset({y})} and wins == 2**m


def controls():
    # The only record needs both an interior and an off-path tip.
    e = {edge(i, j) for i, j in [(0, 1), (0, 2), (2, 3), (3, 4), (3, 5), (4, 5)]}
    paths, _, wins = check(set(range(6)), e, {1, 3}, {4}, [(0, 4)], set())
    assert paths == {edge(2, 5)} and wins == 3
    # Both marked edges at a shared source need separate tips.
    e = {edge(i, j) for i, j in [(0, 1), (2, 4), (3, 4), (2, 5), (4, 5), (3, 6), (4, 6)]}
    paths, _, wins = check(set(range(7)), e, {4}, {2, 3}, [(0, 2), (1, 3)], set())
    assert paths == {edge(5, 6)} and wins == 3
    # One physical deletion can pay the return and enable both glues.
    e.add(edge(7, 5))
    paths, returns, wins = check(set(range(8)), e, {4, 7}, {2, 3}, [(0, 2), (1, 3)], {7})
    assert paths == {edge(5, 6)} and returns == {frozenset({5})} and wins == 2
    # A protected endpoint blocks the return outright.
    e.add(edge(7, 0))
    _, returns, wins = check(set(range(8)), e, {4, 7}, {2, 3}, [(0, 2), (1, 3)], {7})
    assert frozenset() in returns and not wins


if __name__ == '__main__':
    for m in (1, 2, 3):
        fan(m)
    controls()
    general_controls()
    print('Shared tips, restoration prices, paired witnesses and partial returns passed.')
