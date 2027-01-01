"""CommonConcentration local checks, standard library only."""
from itertools import product, combinations
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from random import Random
from record_splits import subsets, conflicts, e, safe, rank

rng = Random(151)
stats = Counter()


@lru_cache(None)
def cost(f):
    if not f:
        return 0
    return 1+min(cost(frozenset(a for a in f if x not in a)) for x in next(iter(f)))


def support(lists, users):
    return set().union(*(a for x in users for a in lists[x]))


def budget(lists, w):
    return max(cost(frozenset(a for x in s for a in lists[x]))-len(s)
               for s in subsets(w))


def seed(rows, w, d):
    r = set()
    bill = Counter()
    while True:
        z = [support(l, r) for l in rows]
        choices = [(x, i) for x in w for i, l in enumerate(rows)
                   if sum(bool(a & z[i]) for a in l[x]) < 3]
        if not choices:
            break
        x, i = rng.choice(choices)
        assert x not in r
        r.add(x)
        bill[i] += 1
        assert bill[i] <= d[i]
    assert len(r) <= sum(d)
    stats['seed steps'] += len(r)


def peel(rows, users, w, d, t):
    v = set(users)
    bill = Counter()
    ledger = [[] for l in rows]
    while True:
        choices = []
        for i, l in enumerate(rows):
            u = {x: support(l, {x}) for x in v}
            for x in v:
                rare = [a for a in l[x] if sum(bool(a & u[y]) for y in v-{x}) < t]
                if len(rare) >= 2:
                    choices.append((x, i, set().union(*rng.sample(rare, 2))))
        if not choices:
            break
        x, i, a = rng.choice(choices)
        if x in w:
            bill[i] += 1
            ledger[i].append(a)
            assert bill[i] <= (2*t-1)*d[i]
        v.remove(x)
    for i, paid in enumerate(ledger):
        bins = [set() for k in range(2*t-1)]
        for j in reversed(range(len(paid))):
            assert sum(bool(a & paid[j]) for a in paid[j+1:]) <= 2*t-2
            next(b for b in bins if not b & paid[j]).update(paid[j])
        stats['charged removals'] += len(paid)
    stats['survivors'] += len(v)
    return v


def stress():
    # The only numerical assumption used in seed and peeling is the
    # price on every sublist of W. Compute the least such allowance.
    for _ in range(45):
        users = set(range(9))
        w = set(rng.sample(sorted(users), 7))
        rows = []
        for i in range(3):
            l = {}
            for x in users:
                r = rng.sample(range(rng.randint(8, 15)), 8)
                l[x] = [frozenset(r[k:k+rng.randint(1, 2)]) for k in range(0, 8, 2)]
            rows.append(l)
        d = [budget(l, w) for l in rows]
        seed(rows, w, d)
        for t in (1, 3, 6, 8):
            core = peel(rows, w, w, d, t)
            assert core <= peel(rows, users, w, d, t)
        cost.cache_clear()
    # Nonvacuous charge: common lists have price four for any nonempty set.
    users = set(range(50))
    row = {x: [frozenset({a}) for a in range(4)] for x in users}
    seed([row], users, [3])
    assert peel([row], users, users, [3], 49) == users


def bins():
    # Bare contacts to two independent labels, plus an exterior bare edge.
    f, u = {0, 1}, {2, 3, 4, 5}
    adj = {2: {0}, 3: {1}, 4: {0, 1}, 5: {1}}
    edges = {e(x, a) for x in u for a in adj[x]} | {e(2, 3)}
    bad = conflicts(f | u, edges)
    assert bad == edges
    c = rank(f | u, bad)
    h = 2
    labels = {x: adj[x] | ({x} if len(adj[x]) == 1 else set()) for x in u}
    all_labels = sorted(set().union(*labels.values()))
    total = count = both = 0
    for trial in product(range(h*2), repeat=len(all_labels)):
        z = dict(zip(all_labels, trial))
        kept = {x for x in u if all(z[a] < h for a in labels[x]) and
                len({z[a] for a in labels[x]}) == 1}
        total += 1
        count += len(kept)
        both += {2, 3} <= kept and z[0] == z[1]
        value = sum(rank({x for x in kept if z[next(iter(labels[x]))] == j}, bad)
                    for j in range(h))
        assert value <= len(f)+h*(c-len(f))
    p = Fraction(1, 4*h)
    assert count == total*len(u)*p and both == total*p*p/h
    stats['bin outcomes'] = total


if __name__ == '__main__':
    bins()
    stress()
    print(dict(stats))
