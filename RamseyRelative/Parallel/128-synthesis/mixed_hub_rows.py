"""Finite controls for MixedHubRows. No search for Ramsey numbers."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from joint_parts import cap
from remote_tips import triangles
from return_joins import induced


def data(g):
    P = g[0]
    W = set(g)-P-{0}
    rows = {i: g[i] & W for i in P}
    F = {i: set() for i in P}
    tips = {}
    for i, j in combinations(sorted(P), 2):
        if any(g[x] & rows[j] for x in rows[i]):
            edge(F, i, j)
        difficult = {x for x in rows[i] & rows[j]
                     if g[x] & rows[i] and g[x] & rows[j]}
        if difficult and i in g[j]:
            assert j in F[i]
            assert all(not g[x] & difficult for x in difficult)
            tips[i, j] = difficult
    return W, rows, F, tips


def sample_check(F, sets, rng):
    L = 1+max(map(len, F.values()))
    weights = {S: Q(1, L**len(S)) for S in sets}
    for i in rng.sample(sorted(F), len(F)):
        hit = sum(w for S, w in weights.items() if i in S)
        assert hit * 4*L >= sum(weights.values())
        prob = Q(1, 2*rng.choice([1, 1, 2, 3]))
        for S in sets:
            if i in S:
                weights[S] *= 1-prob


def trial(g, rng, all_full=False):
    W, rows, F, tips = data(g)
    sets = [S for S in subs(F) if all(not F[i] & S for i in S)]
    sample_check(F, sets, rng)
    out = induced(g, W)
    modes = {}
    for x in range(len(g), len(g)+len(F)-1):
        out[x] = set()
        full, veto = set(), set()
        for i in (set(F) if all_full else rng.choice(sets)):
            pairs = [e for e in tips if e[0] == i]
            if pairs and rng.randrange(2) and not all_full:
                e = rng.choice(pairs)
                veto.add(e)
                row = tips[e]
            else:
                full.add(i)
                row = rows[i]
            for v in row:
                edge(out, x, v)
        modes[x] = full, veto
    before, after = conflicts(g), conflicts(out)
    good, checks = True, 0
    for J in subs(modes)[1:]:
        U = set.union(*(modes[x][0] for x in J))
        veto = set.union(*(modes[x][1] for x in J))
        choices = [S for S in subs(U) if not any(set(e) <= S for e in tips.keys()-veto)]
        good &= max(map(len, choices)) > len(J)
        for T in subs(W):
            if not any(e <= T | J for e in after):
                for A in choices:
                    assert not any(e <= T | A for e in before)
                    checks += 1
    if good:
        assert len(out) == len(g)-2 and cap(out) < cap(g)
    return checks, good, len(tips)


def tests():
    rng = Random(151)
    results = []
    for _ in range(240):
        g = graph(9, [])
        for i, j in combinations(g, 2):
            shared = g[i] & g[j]
            if rng.random() < .49 and not any(g[v] & shared for v in shared):
                edge(g, i, j)
        if 2 <= len(g[0]) <= 6:
            results.append(trial(g, rng))
            if not any(data(g)[2].values()):
                results.append(trial(g, rng, True))
    totals = tuple(map(sum, zip(*results)))
    assert min(totals) > 0
    return totals


def physical():
    g = graph(1, [])
    expected = {}
    for _ in range(3):
        labels = [add(g) for _ in range(5)]
        tips = [add(g) for _ in range(5)]
        for i, a in enumerate(labels):
            b = labels[(i+1) % 5]
            edge(g, 0, a)
            edge(g, a, b)
            expected[min(a, b), max(a, b)] = {tips[i]}
            edge(g, a, add(g))
            rim = [tips[i-1], tips[i]]+[add(g) for _ in range(3)]
            for x, y in zip(rim, rim[1:]+rim[:1]):
                edge(g, a, x)
                edge(g, x, y)
                z = add(g)
                edge(g, x, z)
                edge(g, y, z)
    W, rows, F, B = data(g)
    assert expected == B and all(len(F[i]) == 4 for i in F)
    assert all(not set.intersection(*(g[x] for x in T)) for T in triangles(g))
    assert all(g[x] & g[y] & W for x in W for y in g[x] & W)
    for i in F:
        assert len(rows[i]) == 6
        assert len(set.union(*(B[e] for e in B if i in e))) == 2
    return len(g), sum(map(len, F.values()))//2, len(B)


def shifts():
    for half in (0, 5):
        counts = Counter(tuple((mode-s) % 10 for s in shift)
                         for shift in product((0, 5), *([range(10)]*3))
                         for mode in range(half, half+5))
        assert len(counts) == 10000 and set(counts.values()) == {1}
    for absent in range(1, 40):
        x = Q(absent, 40)
        assert max(5*(1-2*x**4), 2*(1-x**4)) > 5*(1-x)
    for modes in subs(range(10)):
        U = modes & set(range(5))
        D = [{i, (i+1) % 5} for i in range(5) if i+5 not in modes]
        alpha = max(len(S) for S in subs(U) if not any(e <= S for e in D))
        assert alpha >= max(len(U)-len(D), Q(2, 5)*len(U))


if __name__ == "__main__":
    print("returns, certified schedules, difficult pairs", tests())
    print("vertices, path pairs, difficult pairs", physical())
    shifts()
    print("shift counts and local returns OK")
