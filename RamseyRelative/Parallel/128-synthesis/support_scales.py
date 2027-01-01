"""Exact small regressions for SupportScales. Standard library only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

from prescribed_completion import edge, ok
from seed_payment import conflicts, subsets
from shared_completion import control


def trial(rng):
    users = set(range(6))
    tokens = set(range(3))
    need = {x: frozenset(t for t in tokens if rng.randrange(2)) for x in users}
    pairs = list(combinations(users, 2))
    orig = {p for p in pairs if rng.randrange(4) == 0}
    supp = {p: {r for r in range(3) if rng.randrange(4) == 0} for p in pairs}
    bins = defaultdict(set)
    hard = set(orig)
    for p in pairs:
        i = need[p[0]] & need[p[1]]
        if not i and supp[p]:
            hard.add(p)
        if i:
            for r in supp[p]:
                bins[i, r].add(p)
    z = rng.choice([Q(2, 3), Q(4, 5), Q(9, 10)])
    lam = z**3
    def joint(p):
        return lam**2 / z**len(need[p[0]] & need[p[1]])
    bill = lam*len(users) - len(tokens)*z - sum(map(joint, hard))
    bill -= sum(min(z**len(i), lam**2*len(ps)/z**len(i))
                for (i, r), ps in bins.items())
    exact = Q(0)
    seen = dict.fromkeys(pairs, Q(0))
    for active in subsets(tokens):
        prob = z**len(active)*(1-z)**(len(tokens)-len(active))
        pool = {x for x in users if need[x] <= active}
        rates = {x: lam/z**len(need[x]) for x in pool}
        for live in subsets(pool):
            p = prob*prod(rates[x] if x in live else 1-rates[x] for x in pool)
            hits = {pair for pair in pairs if set(pair) <= live}
            for pair in hits:
                seen[pair] += p
            keep = live - {x for x, y in hits & hard}
            paid = set().union(*(supp[t] for t in hits if set(t) <= keep))
            assert not any(set(t) <= keep for t in orig)
            assert len(paid) <= sum(bool(ps & hits) for ps in bins.values())
            exact += p*(len(keep)-len(active)-len(paid))
    assert seen == {p: joint(p) for p in pairs}
    assert exact >= bill


def tree(h):
    # Reuse the core/module inequalities checked by control(1).
    m = 2**h
    users = set(range(m, 2*m))
    es = set()
    bit = {}
    for v in range(1, m):
        a, b = (v, 0), (v, 1)
        es.add(edge(a, b))
        bit[v] = [set(), set()]
    for x in users:
        j = x
        while j > 1:
            bit[j//2][j%2].add(x)
            es.add(edge(x, (j//2, j%2)))
            j //= 2
    assert conflicts(set().union(*es), es) == es
    assert all(sum(x in a and y in b or y in a and x in b
                   for a, b in bit.values()) == 1 for x, y in combinations(users, 2))
    for l in range(h):
        assert sum(len(bit[v][0]) for v in range(2**l, 2**(l+1))) == m//2
    for s in subsets(users):
        cost = sum(bool(a & s and b & s) for a, b in bit.values())
        assert cost == max(0, len(s)-1)
        assert len(s) + 18 - bool(s) + m-1-cost == 18+m-1


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(80):
        trial(rng)
    control(1)
    for u, v in [(1, 1), (2, 5), (4, 4), (7, 2)]:
        for p in [Q(1, 7), Q(2, 3)]:
            hit = sum(p**len(s)*(1-p)**(u+v-len(s))
                      for s in subsets(range(u+v))
                      if s & set(range(u)) and s & set(range(u, u+v)))
            assert hit == (1-(1-p)**u)*(1-(1-p)**v)
            assert hit <= min(1, u*v*p*p)
    for h in range(1, 5):
        tree(h)
    print("80 exact joint sampling tests, core and all tree subsets through height 4 passed.")
