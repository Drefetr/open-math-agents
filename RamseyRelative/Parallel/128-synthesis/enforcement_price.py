"""Checks of EnforcementPrice. Small joins and factored switches only."""
from collections import Counter
from itertools import combinations, product
from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced


def ranks(g, row=frozenset()):
    bans = conflicts(g)
    sets = [s for s in subs(g) if safe(s, bans)]
    return max(map(len, sets)), max(len(s) for s in sets if not s & row)


def append(g, row):
    v = max(g, default=-1)+1
    g[v] = set()
    for x in row:
        edge(g, x, v)


def support_test(g, I, stats):
    bans = conflicts(g)
    allowed = [s for s in subs(g) if not s & I and safe(s, bans)]
    maximal = [s for s in allowed if not any(s < t for t in allowed)]
    for Z in subs(g):
        best = 0
        for T in maximal:
            lost = [{x, y} for x, y in combinations(T-Z, 2)
                    if y in g[x] and g[x] & g[y] <= Z]
            cover = min(len(P) for P in subs(T-Z) if all(P & e for e in lost))
            best = max(best, len(T-Z)-cover)
            stats['nonzero covers'] += cover > 0
        assert ranks(induced(g, set(g)-Z), I-Z)[1] == best
        stats['support tests'] += 1


def small(stats):
    A, B = {0, 1}, {2, 3}
    pairs = [frozenset(A), frozenset(B)]
    for spare in subs({4, 5}):
        g = graph(8, [(0, 1), (2, 3)])
        W = set(range(4)) | spare
        g = induced(g, W | {6, 7})
        for i, side in enumerate((A, B)):
            for x in side:
                edge(g, x, 6+i)
                if 4+i in spare:
                    edge(g, x, 4+i)
        for I in subs(W):
            if any(g[x] & I for x in I):
                continue
            for adjacent in (False, True):
                k = induced(g, set(g))
                bound = ranks(k, I)
                if adjacent:
                    edge(k, 6, 7)
                edge(k, 6, 7)
                append(k, A | B)
                after = ranks(k, I)
                assert after == bound
                stats['glues'] += 1
        edge(g, 6, 7)
        if not spare:
            assert ranks(g, {0, 2}) == (4, 3)
            h = induced(g, set(g))
            h[6].remove(7)
            h[7].remove(6)
            assert ranks(h, {0, 2}) == (4, 4)
        support_test(g, {0, 2}, stats)
        c = ranks(g)[0]
        old = conflicts(g)
        for I in ({0}, {0, 2}, spare):
            for d, r in ((1, 1), (1, 2), (2, 1)):
                target = c-d
                if r > target:
                    continue
                lists = [S for S in subs(W) if safe(S, old) and
                         (len(S) == target+1 or (not S & I and len(S) == target-r+1))]
                lifts = {}
                for R in subs(pairs):
                    lifts[R] = []
                    for S in lists:
                        tips = [g[x] & g[y] & W for x, y in combinations(S, 2)
                                if y in g[x] and {x, y} not in R]
                        lifts[R].extend((S, S.union(t)) for t in product(*tips))
                best = len(W)+1
                for Z in subs(W):
                    if len(Z) > best:
                        continue
                    viable = physical = False
                    for F in subs([(a, b) for a, b in product(A-Z, B-Z)
                                   if not {a, b} <= I]):
                        if len(F) == 4:
                            continue
                        R = set()
                        hits = set()
                        for x, y in F:
                            clashes = [(a, b) for a, b in F-{(x, y)} if x == a or y == b]
                            if not clashes:
                                hits.add(frozenset((x, y)))
                            for a, b in clashes:
                                R.add(pairs[int(a == x)])
                                hits.add(frozenset((a, b, x, y)))
                        # Use the realization itself as mask and support policy.
                        passes = all(support & Z or not safe(S, hits)
                                     for S, support in lifts[frozenset(R)])
                        out = induced(g, W-Z)
                        for x, y in F:
                            edge(out, x, y)
                        for _ in range(r):
                            append(out, I-Z)
                        works = ranks(out)[0] <= target
                        assert passes == works
                        viable |= passes
                        physical |= works
                        stats['two-list outputs'] += 1
                    assert viable == physical
                    if viable:
                        best = len(Z)
                assert best <= len(W)
                stats['positive prices'] += best > 0


def switches(stats):
    # Two pentagons with one spare each. Test the price formula only,
    # without claiming the high chromatic obstruction on pentagons.
    links = [[(i+j, i+(j+1) % 5) for j in range(5)] for i in (0, 5)]
    g = graph(14, links[0]+links[1]+[(12, 13)])
    for x in range(10):
        for i in (10, 12):
            edge(g, x, i+x//5)
    U = set(range(12))
    options = [set(a+b) for a, b in product(*links)]
    m, h = 6, len(options)
    J = m*(h*(len(U)-4)+h-1)
    c = J+10

    def tree(loss):
        # Gains above all path units. Track empty and nonempty choices.
        if len(loss) == 1:
            return 0, 1-loss[0]
        k = len(loss)//2
        a, b = tree(loss[:k])
        x, y = tree(loss[k:])
        return a+x+1, max(a+y+1, b+x+1, b+y)

    for removed, expected in [(set(), (0, 0)), ({12, 13}, (0, 0)),
                              ({10, 12}, (1, 3)), ({10, 12, 13}, (1, 3)),
                              ({10, 11, 12, 13}, (2, 6))]:
        H = induced(g, set(g)-removed)
        bans = conflicts(H)
        cap = avoid = 0
        for S in subs(H):
            if not safe(S, bans):
                continue
            loss = [len((S & U)-option) for option in options]
            empty, active = tree(loss)
            assert max(empty, active) == h-1+int(min(loss) == 0)
            avoid = max(avoid, len(S)+J)
            cap = max(cap, len(S)+J+m*(max(empty, active)-h+1))
            stats['switch traces'] += 1
        assert (c-cap, c-avoid) == expected


if __name__ == '__main__':
    counts = Counter()
    small(counts)
    switches(counts)
    print(dict(counts))
