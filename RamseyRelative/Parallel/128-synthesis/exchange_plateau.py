"""ExchangePlateau finite rank and witness checks, no Ramsey table."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets

stats = Counter()
rng = Random(151)


def check(vertices, edges, regions, h, lam, drop, frozen):
    full = conflicts(vertices, edges)
    cap = rank(vertices, full)
    lists = subsets(range(len(regions)))
    added = {b: frozenset().union(*(regions[i] for i in b)) for b in lists}
    x = vertices-added[lists[-1]]
    cost = len(vertices-x)

    @lru_cache(None)
    def rules(host):
        return full if frozen else conflicts(host, edges)

    @lru_cache(None)
    def r(host):
        return rank(host, rules(host))

    @lru_cache(None)
    def best(d):
        return max((h*r((x | added[b])-d)-len(b), b) for b in lists)

    d = frozenset()
    while True:
        value, _ = best(d)
        if r(x-d) <= cap-drop:
            assert len(vertices-(x-d)) < cost+lam*drop
            assert rank(x-d, conflicts(x-d, edges)) <= cap-drop
            stats["early deletion"] += 1
            return
        assert len(d) <= lam*(drop-1)
        vetoes = [z for z in subsets(vertices-d) if len(z) < lam]
        step = next((z for z in vetoes if lam*(value-best(d|z)[0]) > h*len(z)), None)
        if step is None:
            break
        d |= step
        assert h*len(d) < lam*(h*cap-best(d)[0])
        stats["charged step"] += 1

    for z in vetoes:
        if r(x-(d|z)) <= cap-drop:
            assert len(vertices-(x-(d|z))) < cost+lam*drop
            stats["last veto deletion"] += 1
            return
    stats["obstruction"] += 1
    for z in vetoes:
        _, b = best(d|z)
        released = (x | added[b])-d
        limited = released-z
        size = r(limited)
        assert (cap-size)*h+len(b) <= h*(drop-1)
        assert r(released) == size
        t = next(s for s in subsets(limited) if len(s) == size and safe(s, rules(limited)))
        for a in lists:
            host = (x | added[a])-d
            assert (r(host)-size)*h*lam <= (len(a)-len(b))*lam+len(z)*h
            stats["list comparisons"] += 1
        if h*len(z) < lam:
            for i in b:
                smaller = (x | added[b-{i}])-d
                assert r(smaller) < size
                if t <= smaller:
                    assert not frozen
                    assert any(p <= t and p not in rules(released)
                               for p in rules(smaller) if len(p) == 2)
                    stats["tip only"] += 1
        if not frozen:
            continue
        # Check all allowed conflict projections against this one optimum.
        for more in lists:
            if more & b:
                continue
            host = (x | added[b|more])-d
            allowance = (len(more)*lam+len(z)*h)//(lam*h)
            if allowance >= len(host-t):
                continue
            for s in subsets(host):
                if not safe(s, full) or len(s-t) <= allowance:
                    continue
                options = [[(i, j) for i in f & (s-t) for j in f & (t-s)]
                           for f in full if f <= s|t]
                assert all(options)
                for projection in product(*options):
                    for u in subsets(s-t):
                        assert len(u) <= len({j for i, j in projection if i in u})+allowance
                    stats["Hall projections"] += 1


def leaf_control():
    # A pentagon with private leaves, connected by a bridge to an edge.
    v = frozenset(range(12))
    edges = {e(i, (i+1)%5) for i in range(5)} | {e(i, i+5) for i in range(5)}
    edges |= {e(0, 10), e(10, 11)}
    x = v-set(range(5))
    assert rank(v, edges) == rank(x, edges) == 6
    h = 3

    def score(d):
        return max(h*rank((x-d)|a, edges)-len(a) for a in subsets(range(5)))

    for d in subsets(range(5, 10)):
        for leaf in set(range(5, 10))-d:
            assert score(d)-score(d|{leaf}) >= 1
            stats["leaf vetoes"] += 1


def main():
    leaf_control()
    # The tip 2 unlocks 01. Two private leaves on 2 force it out of
    # every maximum when the full triangle is present.
    check(frozenset(range(5)), {e(0, 1), e(0, 2), e(1, 2), e(2, 3), e(2, 4)},
          [{2}], 3, 1, 2, False)
    for _ in range(60):
        v = frozenset(range(7))
        edges = {p for p in pairs(v) if rng.random() < .32}
        if any(len(s) == 4 and all(p in edges for p in pairs(s)) for s in subsets(v)):
            continue
        regions = [{i for i in v if rng.random() < .2} for _ in range(3)]
        h, lam, drop = rng.choice((2, 3, 5)), rng.choice((1, 2, 3)), rng.choice((1, 2, 3))
        for frozen in (True, False):
            check(v, edges, regions, h, lam, drop, frozen)
    for key in ("early deletion", "charged step", "obstruction", "tip only", "Hall projections"):
        assert stats[key]
    print(dict(stats))


if __name__ == "__main__":
    main()
