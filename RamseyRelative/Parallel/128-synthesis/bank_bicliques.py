"""Finite regressions for BankBicliques.md. Standard library only."""
from itertools import combinations, permutations
from math import perm
from random import Random


def count(out, k):
    r = len(out)
    arcs = sum(map(len, out))
    assert all(i not in row for i, row in enumerate(out))
    pred = [{i for i, row in enumerate(out) if j in row} for j in range(r)]
    lists = [set.intersection(*(out[i] for i in src))
             for src in permutations(range(r), k)]
    assert sum(map(len, lists)) == sum(perm(len(p), k) for p in pred)
    total = sum(perm(len(row), k) for row in lists)
    # Use exact integer arithmetic at the actual density.
    if r * arcs**k >= 2*k * (2*r*r)**k:
        assert total * (4*r*r)**(k*k) >= r**(2*k) * arcs**(k*k)
        return 1
    return 0


def geometry(k, shared):
    g = {}

    def add(a, b):
        g.setdefault(a, set()).add(b)
        g.setdefault(b, set()).add(a)

    left = [("s", i) for i in range(k)]
    right = [("t", j) for j in range(k)]
    outside = [("x", h) for h in range(2*k)]
    banks = {p: {p, ("partner", p)} for p in left + right}
    for p in left + right:
        q = ("partner", p)
        add(p, q)
        for x in outside:
            add(p, x)
            add(q, x)
    for s in left:
        for t in right:
            add(s, t)
            for h in range(2):
                u = ("tip", t, None if shared else s, h)
                banks[t].add(u)
                add(s, u)
                add(t, u)

    for v in g:
        for w in g[v]:
            common = g[v] & g[w]
            assert common and all(common.isdisjoint(g[u]) for u in common)
    for p, bank in banks.items():
        assert all((g[a] & g[b]).isdisjoint(bank)
                   for a, b in combinations(bank, 2) if b in g[a])
        for x in outside:
            assert g[x] & bank == {p, ("partner", p)}
    for t in right:
        paid = set()
        for s in left:
            pairs = [set((a, b)) for a, b in combinations(g[s] & banks[t], 2)
                     if b in g[a]]
            assert len(pairs) == 2 and set.intersection(*pairs) == {t}
            tips = set.union(*pairs) - {t}
            assert all(g[x].isdisjoint(tips) for x in outside)
            paid.update(tips)
        assert len(paid) == (2 if shared else 2*k)


def load_test():
    rng = Random(151)
    for limit in (1, 2, 4, 8):
        load = [0]*30
        owners = []
        for _ in range(100):
            centre, *tips = rng.sample(range(30), rng.randrange(2, 9))
            free = [t for t in tips if load[t] < limit]
            chosen = load[centre] < limit and len(free) >= 2
            if chosen:
                for p in [centre] + free[:2]:
                    load[p] += 1
            owners.append((centre, tips, chosen))
        assert max(load) <= limit
        assert load.count(limit)*limit <= 3*len(owners)
        for centre, tips, chosen in owners:
            if load[centre] < limit and sum(load[t] < limit for t in tips) >= 2:
                assert chosen


if __name__ == "__main__":
    load_test()
    for size in (2, 5):
        for share in (True, False):
            geometry(size, share)
    rng = Random(128)
    for k, r in ((1, 16), (2, 48), (3, 64)):
        assert count([set(range(r)) - {i} for i in range(r)], k)
        for density in (.5, .95):
            count([{j for j in range(r) if i != j and rng.random() < density}
                   for i in range(r)], k)
    print("OK: two-tip loads, shared and private witnesses, directed tuple counts")
