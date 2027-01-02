"""Finite checks for NeighbourhoodCodes. No asymptotic estimates assumed."""
from itertools import combinations
from collections import Counter
from fractions import Fraction

from coded_veto import subsets, switches


def codes():
    # Two disjoint pentagons. Overlapping traces with uniform centres in each.
    sites = range(10)
    def neighbours(x):
        return {5*(x//5)+(x+i) % 5 for i in (-1, 1)}
    rows = [set(range(10)), set(range(5, 15))]
    contacts = [neighbours(i % 5) | neighbours(5+(i//2) % 5)
                for i in range(15)]
    def independent(j):
        return all(not (neighbours(i) & j) for i in j)
    assert all(independent(c) for c in contacts)
    choices = [j for j in subsets(10) if independent(j)]
    alpha = max(map(len, choices))
    assert alpha == 4
    for a in rows:
        for j in choices:
            if not j:
                continue
            small = set(sorted(j)[:2])
            hit = {x for x in a if contacts[x] & small}
            assert len(hit) >= (alpha if len(small) == 2 else 1)
            assert sum(bool(contacts[x] & j) for x in a) >= len(j)


def thinning():
    # Check the padded, predictable sample exactly including early exhaustion.
    n, length = 6, 3
    graph = {(i, i+1) for i in range(n-1)} | {(0, 3), (2, 5)}
    p = Fraction(1, 16)
    law = Counter()
    for flags in subsets(n+length):
        clear = [i for i in range(n) if not any(
            x in flags and y == i for x, y in graph)]
        kept = set(clear) & flags
        assert all(not {x, y} <= kept for x, y in graph)
        assert n-len(clear) <= sum(x in flags for x, y in graph)
        sample = (clear+list(range(n, n+length)))[:length]
        law[tuple(i in flags for i in sample)] += (
            p**len(flags)*(1-p)**(n+length-len(flags)))
    assert len(law) == 2**length
    for word, mass in law.items():
        assert mass == p**sum(word)*(1-p)**(length-sum(word))


def switch_host():
    u = 2
    options = list(map(set, combinations(range(2*u), u)))
    f = len(options)
    tree = switches(list(range(f)))
    levels = []
    for chosen in subsets(f):
        available = set(range(2*u))
        for i in chosen:
            available &= options[i]
        score = len(chosen)+sum(not (chosen & a and chosen & b)
                                for a, b in tree)
        levels.append((available, score))
    cap = 2*u*f+u
    for t in subsets(2*u):
        rank = len(t)+2*u*max(score for a, score in levels if t <= a)
        assert rank <= cap and (rank == cap) == (t in options)
        if not t:
            assert rank == cap-u
        if cap-rank < u:
            assert min(len(a-t) for a in options) <= cap-rank
        assert all(t & a for a in options) == (len(t) > u)


def trim():
    # One fixed packing, including a maximal trace omitted by the packing.
    u, z = 8, 1
    traces = [set(range(16)), set(range(4, 20)), set(range(15))]
    reps = [set(sorted(t)[:u]) for t in traces[:2]]
    for t in traces:
        i = next(i for i, b in enumerate(traces[:2]) if len(t ^ b) <= z)
        for x in [None, *t]:
            s = t-{x}
            # Worst possible deletion disjoint from this selection.
            y = set(range(20))-s
            survivors = reps[i]-y
            assert len(survivors) >= u//2
            assert len(reps[i]-s) <= len(t-s)+z
            for a in reps:
                if len(a-y) >= u//2:
                    assert len((a-y)-s) <= len(a-s)


def peel():
    # Every removal can use the low-frequency points, in any order.
    family = [{0, 1, 2}, {0, 2, 3}, {0, 1, 3}, {0, 2, 4}, {2, 4, 5}]
    def check(sets, used, quota, limit):
        counts = Counter(x for a in sets for x in a)
        assert max(used.values(), default=0) <= limit
        moves = 0
        for i, a in enumerate(sets):
            for chosen in combinations([x for x in a if counts[x] <= limit], quota):
                moves += 1
                check(sets[:i]+sets[i+1:], used+Counter(chosen), quota, limit)
        if not moves:
            assert all(sum(counts[x] > limit for x in a) > len(a)-quota
                       for a in sets)
    for limit in (1, 2, 3):
        check(family, Counter(), 2, limit)


if __name__ == "__main__":
    codes()
    thinning()
    switch_host()
    trim()
    peel()
    print("Neighbourhood codes, predictable trials, switch host and trimming passed.")
