"""Direct checks for TraceJoins. Standard library only."""
from itertools import combinations, product
from collections import Counter

from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced, colour


def check_prices(stats):
    A, B = {0, 1}, {2, 3}
    pairs = [frozenset(A), frozenset(B)]
    W = set(range(6)) | {8, 9, 10, 11}
    B.add(10)
    cells = set(product(A, B))
    for spare in subs({4, 5}):
        g = graph(12, [(10, 11), (4, 8), (5, 9), (6, 7), (0, 1), (2, 3)])
        for i, side in enumerate((A, B)):
            for x in side:
                edge(g, x, 6+i)
                if 4+i in spare and x != 10:
                    edge(g, x, 4+i)
        old = conflicts(g)
        c = max(len(S) for S in subs(g) if safe(S, old))
        tops = [S for S in subs(W) if len(S) == c and safe(S, old)]
        records = {}
        for policy in subs(pairs):
            records[policy] = []
            for S in tops:
                tips = [g[x] & g[y] & W for x, y in combinations(S, 2)
                        if y in g[x] and {x, y} not in policy]
                records[policy].extend((S, S.union(t)) for t in product(*tips))
        for Z in [set()] + [{x} for x in W]:
            H = induced(g, W-Z)
            candidates = [S for S in subs(H) if len(S) >= c]
            for F in subs([(x, y) for x, y in cells if not Z & {x, y}]):
                if set(product(A, {2, 3})) <= F:
                    continue
                out = induced(H, set(H))
                for x, y in F:
                    edge(out, x, y)
                bans = conflicts(out)
                R = frozenset(e for e in pairs if not e & Z and
                              set.intersection(*(out[x] for x in e)) & ((A | B)-e))
                # Bare cells and pairs of clashing cells, independently of bans.
                kills = set()
                for x, y in F:
                    partners = [(a, b) for a, b in F if
                                (x == a and y in H[b]) or (y == b and x in H[a])]
                    if not partners:
                        kills.add(frozenset((x, y)))
                    for a, b in partners:
                        kills.add(frozenset((x, y, a, b)))
                predicted = {S for S, support in records[R]
                             if not support & Z and safe(S, kills)}
                actual = {S for S in candidates if safe(S, bans)}
                assert actual == predicted
                if actual and not any(S in actual and not support & Z for S, support in records[frozenset()]):
                    stats['newly live'] += 1
                stats['outputs'] += 1
                stats['restorations'] += bool(R)
                stats['surviving maxima'] += bool(actual)


def switches(stats):
    # Two opposite edges and one extra edge, spare tips 6,7 and pivots 8,9.
    g = graph(10, [(0, 1), (2, 3), (4, 5), (8, 9)])
    for x in range(6):
        for tip in (6, 8):
            edge(g, x, tip + int(x >= 4))
    U = set(range(8))
    bans = conflicts(g)
    m = len(g)-3
    left, right = {0, 1, 4, 5}, {2, 3, 4, 5}
    # A physical level with three options. Enumerate switch endpoints
    # and each private path locally, conditional on its two terminals.
    for allowed in ([left, left, right], [left]*3):
        best, seen = 0, set()
        for S in subs(g):
            if not safe(S, bans):
                continue
            level = 0
            for opts in subs(range(3)):
                score = len(opts)
                for L, R in [({0}, {1, 2}), ({1}, {2})]:
                    score += max(a+b for a, b in product(range(2), repeat=2)
                                 if not (a*b or a and L & opts or b and R & opts))
                for i, D in enumerate(allowed):
                    for x in U-D:
                        score += max(a+b for a, b in product(range(2), repeat=2)
                                     if not (a*b or a and i in opts or b and x in S))
                level = max(level, score)
            assert level == 14 + any(S & U <= D for D in allowed)
            total = len(S)+m*level
            best = max(total, best)
            if total == 4+15*m and S <= U:
                seen.add(S)
            stats['base traces'] += 1
        assert best == 4+15*m and seen == set(map(frozenset, allowed))


def mixed(stats):
    # Shadow of a pentagon in each core. No 3-colouring on either side.
    g = graph(26, [(11, 12), (24, 25)])
    for shift in (0, 13):
        for x in range(5):
            for y in ((x-1) % 5, (x+1) % 5):
                edge(g, shift+x, shift+y)
                edge(g, shift+x+5, shift+y)
            edge(g, shift+10, shift+x+5)
        core = set(range(shift, shift+11))
        assert colour(g, core, 3) is None
        for x in core:
            edge(g, x, 24-shift)
    demands = [(x, y, 24-shift, 25-shift) for shift in (0, 13)
               for x, y in combinations(range(shift, shift+11), 2) if y in g[x]]
    bans = conflicts(g)
    for D in demands:
        assert any(len(t) == 3 and t <= set(D) for t in bans)
    stats['mixed hits'] += len(demands)


if __name__ == '__main__':
    counts = Counter()
    check_prices(counts)
    assert counts['newly live'] and counts['surviving maxima'] > counts['newly live']
    switches(counts)
    mixed(counts)
    print(dict(counts))
