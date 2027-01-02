"""Small exact checks for SampledReturns, independent of asymptotic constants."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log, prod


def subsets(s):
    for k in range(len(s)+1):
        for item in combinations(sorted(s), k):
            yield set(item)


def conflicts(v, edges):
    pairs = [e for e in edges if e <= v]
    triples = [set(t) for t in combinations(v, 3)
               if all(set(e) in pairs for e in combinations(t, 2))]
    return triples + [e for e in pairs if not any(e <= t for t in triples)]


def safe(t, forbidden):
    return not any(f <= t for f in forbidden)


def returns():
    v = set(range(7))
    edges = list(map(set, [(0, 1), (1, 2), (2, 3), (3, 0),
                           (4, 5), (5, 6), (4, 6)]))
    frozen = conflicts(v, edges)
    cap = max(len(t) for t in subsets(v) if safe(t, frozen))
    # (possible points, deletion, guarantee). Each square edge needs
    # different responses to the two exterior singleton choices.
    options = [({0, 1}, {0, 1}, 1), ({1, 2}, {1, 2}, 1),
               ({4, 5}, {4, 5}, 1), ({0, 2}, {0, 1, 2, 3}, 2),
               ({5, 6}, {4, 5, 6}, 2)]
    ids = set(range(len(options)))
    p = [Q(1, i+2) for i in sorted(ids)]
    for i, (b, d, k) in enumerate(options):
        rows = [j for j in subsets(b) if len(j) == k]
        tests = [t for t in subsets(v-d) if safe(t, frozen)]
        assert all(any(safe(t | j, frozen) for j in rows) for t in tests)
        if i < 2:
            assert not any(all(safe(t | j, frozen) for t in tests) for j in rows)
    e = {(i, j): sum(x == y or {x, y} in edges
                     for x in options[i][0] for y in options[j][0])
         for i, j in combinations(sorted(ids), 2)}
    bill = gain = Q(0)
    for chosen in subsets(ids):
        prob = prod(p[i] if i in chosen else 1-p[i] for i in ids)
        paid = set().union(*(options[i][1] for i in chosen))
        drop = max(0, sum(options[i][2] for i in chosen)
                   - sum(e[z] for z in combinations(sorted(chosen), 2)))
        left = conflicts(v-paid, edges)
        assert all(len(t)+drop <= cap for t in subsets(v-paid) if safe(t, left))
        bill += prob * len(paid)
        gain += prob * drop
    assert bill == sum(1-prod(1-p[i] for i in ids if x in options[i][1])
                       for x in v)
    assert gain >= sum(p[i]*options[i][2] for i in ids) - sum(
        p[i]*p[j]*cost for (i, j), cost in e.items())


def sampling():
    # Five-cycle with independent classes and a deterministic inclusion.
    v = set(range(5))
    edges = [{x, (x+1) % 5} for x in v]
    classes = [{0, 2}, {1, 3}, {4}]
    g = 2
    for t in range(1, 5):
        samples = [set().union(classes[-1], *(b for b in classes if b.intersection(draw)))
                   for draw in product(v, repeat=t)]
        p = {x: Q(sum(x in u for u in samples), len(samples)) for x in v}
        for x, y in edges:
            assert Q(sum({x, y} <= u for u in samples), len(samples)) <= p[x]*p[y]
        assert p[0] == p[2] == 1-Q(3, 5)**t
        retained = dict.fromkeys(v, 0)
        total = 0
        for u in samples:
            w = {x for x in u if sum(1/p[y] for y in u if {x, y} in edges) <= 2*g}
            for x in w:
                retained[x] += 1
            sets = [j for j in subsets(w) if safe(j, edges)]
            marg = {x: Q(sum(x in j for j in sets), len(sets)) for x in w}
            for x in w:
                assert log(1/(2*marg[x])) <= 4*log(2)*sum(
                    marg[y] for y in w if {x, y} in edges) + 1e-12
            total += max(len(j) for j in subsets(u) if safe(j, edges))
        assert all(2*retained[x] >= p[x]*len(samples) for x in v)
        assert sum(log(1+g*p[x]) for x in v) <= (4+16*log(2))*g*total/len(samples)


if __name__ == "__main__":
    returns()
    sampling()
    print("Adaptive choices, all joint deletions, physical bills and correlated sampling passed.")
