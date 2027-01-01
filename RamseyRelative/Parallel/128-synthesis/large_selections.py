"""Checks of LargeSelections.md. No external packages."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, log, sqrt
from random import Random


def subsets(a):
    a = tuple(a)
    for k in range(len(a)+1):
        yield from map(frozenset, combinations(a, k))


def edges(a):
    return set(combinations(sorted(a), 2))


def triangle_free(v, g):
    return not any(edges(t) <= g for t in combinations(v, 3))


def check_conditional():
    rng = Random(151)
    systems = events = 0
    kinds = set()
    v = range(5)
    for _ in range(120):
        old = {e for e in sorted(edges(v)) if rng.random() < .22}
        if not triangle_free(v, old):
            continue
        pool = sorted(e for e in edges(v)-old if triangle_free(v, old | {e}))
        candidates = set(rng.sample(pool, min(7, len(pool))))
        p = {e: F(rng.randrange(1, 10), 10) for e in sorted(candidates)}
        legal = {a: prod(p[e] if e in a else 1-p[e] for e in candidates)
                 for a in subsets(candidates) if triangle_free(v, old | a)}
        den = sum(legal.values())
        factors = {}
        for e in candidates:
            c = F(1)
            for t in combinations(v, 3):
                all_edges = edges(t)
                missing = all_edges-old
                if e in missing and missing <= candidates:
                    kinds.add(len(missing))
                    c *= 1-prod(p[f] for f in missing-{e})
            factors[e] = (1-p[e])/(1-p[e]+p[e]*c)
        miss = {b: sum(w for a, w in legal.items() if a.isdisjoint(b))/den
                for b in subsets(candidates)}
        for b in miss:
            assert miss[b] <= prod(factors[e] for e in b)
            for e in candidates-b:
                assert miss[b | {e}] <= miss[b]*factors[e]
                events += 1
        systems += 1
    assert kinds == {2, 3}
    print(systems, "product systems,", events, "conditional inequalities")


def check_tip_bill():
    rng = Random(152)
    v = set(range(6))
    count = shared = 0
    for _ in range(120):
        old = {e for e in sorted(edges(v)) if rng.random() < .32}
        if not triangle_free(v, old):
            continue
        pool = sorted(edges(v)-old)
        candidates = set(rng.sample(pool, min(6, len(pool))))
        tips = {e: {x for x in v-set(e) if edges(set(e) | {x})-{e} <= old}
                for e in candidates}
        constraints = {frozenset(edges(t)-old) for t in combinations(v, 3)
                       if len(edges(t)-old) > 1 and edges(t)-old <= candidates}
        legal = [a for a in subsets(candidates)
                 if not any(t <= a for t in constraints)]
        for x in v:
            uses = {e for e in candidates if x in tips[e]}
            shared += len(uses) > 1
            # Uniform conditioned subsets, p = 1/2.
            assert F(sum(bool(a & uses) for a in legal), len(legal)) <= 1-F(1, 2**len(uses))
        demands = [set(t) for t in combinations(v, 3) if not edges(t) & old]
        for a in legal:
            paid = set().union(*(tips[e] for e in a))
            for t in demands:
                if not any(e in edges(t) or tips[e] & t for e in a):
                    paid.add(min(t))
            live = v-paid
            out = edges(live) & (old | a)
            assert triangle_free(live, out)
            assert all(edges(t) & out for t in combinations(live, 3))
            count += 1
    assert shared
    print(count, "altered outputs,", shared, "shared tip tests")


def cycle(b):
    n = 6*b+3
    runs = [tuple(i*(2*b+1)+2*j for j in range(b)) for i in range(3)]
    contacts = set().union(*runs)
    old = {(i, i+1) for i in range(n-1)} | {(0, n-1)}
    new = {(row[0], row[-1]) for row in runs}
    adj = [set() for _ in range(n)]
    for i, j in old | new:
        adj[i].add(j)
        adj[j].add(i)
    assert all(not adj[i] & adj[j] for i, j in old | new)
    assert not any(i in contacts and j in contacts for i, j in old)
    # A lower witness avoiding the contacts has the required size.
    lower = {(i+1) % n for i in contacts}
    assert len(lower) == 3*b and lower.isdisjoint(contacts)
    assert not any(i in lower and j in lower for i, j in old | new)
    # Every maximum of an odd cycle is an alternating set with one defect.
    maxima = [{(i+2*j) % n for j in range(n//2)} for i in range(n)]
    assert maxima[0].isdisjoint(maxima[1])
    for s in maxima:
        assert any(set(row) <= s for row in runs)
        assert any(i in s and j in s for i, j in new)
    if b == 3:
        all_max = [set(t) for t in combinations(range(n), n//2)
                   if not any(i in t and j in t for i, j in old)]
        assert sorted(map(sorted, all_max)) == sorted(map(sorted, maxima))


def opening():
    # One small literal input, with a seed, a pentagon, and two label cycles.
    # Test independence via a branching recursion on the actual edges.
    from functools import lru_cache
    m, b = 2, 3
    n = 6*b+3
    labels = {2*n, 2*n+1}
    y = 2*n+2
    v = frozenset(range(y+6))
    old, new = set(), set()
    for offset in (0, n):
        old.update((offset+i, offset+(i+1) % n) for i in range(n))
        for j in range(3):
            row = [offset+(2*b+1)*j+2*t for t in range(b)]
            new.add((row[0], row[-1]))
            old.update((i, x) for i in row for x in labels)
    old.update((y+1+i, y+1+(i+1) % 5) for i in range(5))
    old.add((y, y+1))

    def alpha(vertices, g):
        adj = {i: set() for i in v}
        for i, j in g:
            adj[i].add(j)
            adj[j].add(i)

        @lru_cache(None)
        def solve(live):
            if not live:
                return 0
            x = min(live, key=lambda u: len(adj[u] & live))
            rest = live-{x}
            return max(solve(rest), 1+solve(rest-adj[x]))
        return solve(frozenset(vertices))

    cap = m*(3*b+1)+3
    assert alpha(v, old) == cap
    opened = v-{y, y+1}
    assert alpha(opened, old) == alpha(opened-labels, old) == cap-1
    assert alpha(opened-labels, old | new) == cap-1-m
    print("Opening and installed ranks passed")


if __name__ == "__main__":
    check_conditional()
    check_tip_bill()
    for b in range(3, 33):
        cycle(b)
    b = 10000
    assert b*(b-1)//2-(b-1) > 8*(1+sqrt(3*b-2))*log(6*b+3)
    print("Cycle runs and uniform estimate passed")
    opening()
