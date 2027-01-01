"""Small physical checks and a factored separation for FirstStepRows."""
from collections import Counter
from itertools import combinations, product
from random import Random

from candidate_reset import safe
from class_concentration import attach, projection, table
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from matched_wiring import matching


def paths(F, blocks):
    def extend(i, left, right):
        if i == len(blocks):
            return len(left)
        return max([extend(i+1, left, right)] + [
            extend(i+1, left | {x}, right | {y})
            for x in F.keys()-left for y in (F[x] & blocks[i])-right])
    return extend(0, set(), set())


def check(base, L, R, a, b, rng, stats):
    W = set(base)
    old = attach(base, [R]*b)
    B = set(old)-W
    G = attach(old, [L]*a)
    A = set(G)-set(old)
    bans = conflicts(G)
    c = max(table(G, W).values())
    d = c-max(len(s)+a+b for s in subs(W) if safe(s | A | B, bans))
    if not d and len(L & R) >= a:
        return
    F = projection(G, [L, R], rng)

    def reached(U):
        return set().union(*(F[x] for x in L-U))

    X = [set(rng.sample(sorted(L), min(i, len(L)))) for i in [0, *range(a)]]
    if not d:
        X[-1] = L & R
    tests = X if d else X[:-1]
    rows = [(L-U) | (R-reached(U)) for U in tests]
    if not d:
        rows.append((L-X[-1]) | B)
    assert all(safe(row, bans) for row in rows)
    out = attach(old, rows)
    assert len(out) == len(G)+1
    stats['installations'] += 1
    stats['overlap'] += bool(L & R)
    stats['marked'] += any(len(e) == 3 for e in bans)
    output = table(out, set(old))
    stats['gains'] += max(output.values()) <= c
    for S, val in output.items():
        if val <= c:
            continue
        T = S | A
        assert val == c+1 and len(T) == c and not T & B and safe(T, bans)
        v = min(B)
        blocks = [e-{v} for e in bans if v in e and e-{v} <= T]
        assert all(e & reached(Xj) for Xj in tests for e in blocks)
        residual = {frozenset(U): matching([e & reached(U) for e in blocks])
                    for U in subs(L)}
        assert all(n >= b+d for U, n in residual.items() if any(U <= x for x in tests))
        flow = paths(F, blocks)
        assert flow == min(len(U)+n for U, n in residual.items())
        m = b+d
        for k in range(1, m):
            loads = Counter()
            for y in R:
                first = {x for x in L if y in F[x]}
                if len(first) <= k:
                    loads.update(first)
            heavy = {x for x in L if k*loads[x] >= m}
            for U, n in residual.items():
                for Xj in tests:
                    if len(U) <= k:
                        assert m-n <= sum(loads[x] for x in U-Xj)
                        stats['load checks'] += 1
            if all(any(U <= Xj for Xj in tests) for U in subs(heavy) if len(U) <= k):
                assert flow > k
                stats['heavy covers'] += 1
        stats['excesses'] += 1
        stats['positive deficit'] += d > 0
        stats['multiple paths'] += flow > 1
        stats['link blockers'] += any(len(e) == 2 for e in blocks)


def separation(a, b, q):
    h = a*(a-1)
    c = a+h+h*q+q
    groups = set(range(h))
    tests = [set(range(i, i+a-1)) for i in range(0, h, a-1)]
    # Leaves dominate x. For fixed active selector groups the matching
    # contributes q exactly when at least one of its sides is available.
    def best(hit, force_B=False):
        return h+max(b*use+q*len(P)+q*sum(
            i not in P or (not use and i not in hit and P <= {i})
            for i in groups) for use in ([1] if force_B else [0, 1])
            for P in subs(groups))
    assert best(set())+a == c
    assert best(set(), True)+a == c-q+b
    for menu, target in [(tests, c), ([tests[0]]*a, c+1)]:
        assert max(1+len(I)+best(set().union(*(menu[i] for i in I)))
                   for I in subs(range(a))) == target


if __name__ == '__main__':
    rng, stats = Random(151), Counter()
    L, R = set(range(3)), set(range(3, 6))
    check(graph(6, list(product(L, R))), L, R, 2, 2, rng, stats)
    for _ in range(400):
        base = graph(6, [])
        for x, y in combinations(base, 2):
            if rng.random() < .45 and all(not base[v] & base[x] & base[y]
                                          for v in base[x] & base[y]):
                edge(base, x, y)
        links = [set(s) for s in subs(base) if s and all(
            not base[x] & base[y] & s for x, y in combinations(s, 2) if x in base[y])]
        check(base, *rng.sample(links, 2), rng.randint(2, 4), rng.randint(1, 2), rng, stats)
    print(dict(stats))
    assert all(stats.values())
    for args in [(3, 1, 2), (3, 3, 6), (4, 4, 7)]:
        separation(*args)
    print('Factored separation passed')
