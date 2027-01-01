"""Finite checks for DenseLabelGroups.md, using no Ramsey table."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random
from record_splits import e, pairs, conflicts

rng = Random(151)


def extraction():
    # Test the deterministic counting step with arbitrary integer cutoffs.
    totals = Counter()
    for _ in range(100):
        labels = set(range(24))
        overlap = {p for p in pairs(labels) if rng.random() < .14}
        closed = {i: {i} | set().union(*(p for p in overlap if i in p))
                  for i in labels}
        size = max(map(len, closed.values()))
        rows = []
        for j in range(48):
            i = rng.randrange(5)
            rest = sorted(labels - closed[i] - set(range(5)))
            rows.append({i, rng.choice(rest)})
        n = Counter(i for row in rows for i in row)
        for cut in (2, 4, 6, 8):
            freq = {i for i in labels if n[i] >= cut}
            keep = [row for row in rows if len(row & freq) <= 1]
            assert cut*len(freq) <= sum(n.values())
            rare = failed = eligible = 0
            for x, y in combinations(keep, 2):
                clashes = [(i, j) for i in x for j in y if i in closed[j]]
                low = any(i not in freq or j not in freq for i, j in clashes)
                good = any(i in freq and j in freq and i != j for i, j in clashes)
                # Equality of frequent labels is a failure for the density
                # count even though it prevents eligibility.
                same = bool(x & y & freq)
                rare += low
                eligible += not clashes
                failed += not good
                assert good or low or same or not clashes
                totals["equal"] += same
                totals["mixed"] += any((i in freq) != (j in freq) for i,j in clashes)
            assert rare <= sum(n.values()) * size * (cut-1)
            equal = sum(comb(n[i], 2) for i in freq)
            assert failed <= eligible + rare + equal
    assert min(totals.values()) > 0
    return totals


def draws():
    # Exact law of successive distinct draws on uneven label weights.
    checks = 0
    for _ in range(12):
        masses = [rng.randint(9, 11) for _ in range(10)]
        p = [Q(x, sum(masses)) for x in masses]
        assert 4*max(p) <= Q(1, 2)
        law = {(): Q(1)}
        for _ in range(4):
            nxt = {}
            for prefix, prob in law.items():
                remaining = 1-sum(p[i] for i in prefix)
                for i in range(len(p)):
                    if i not in prefix:
                        nxt[prefix+(i,)] = prob*p[i]/remaining
            law = nxt
        assert sum(law.values()) == 1
        for a, b in combinations(range(4), 2):
            marginal = Counter()
            for seq, prob in law.items():
                marginal[seq[a], seq[b]] += prob
            for (i, j), prob in marginal.items():
                assert i != j and prob <= 4*p[i]*p[j]
                checks += 1
    return checks


def allocation():
    # Real bipartite hosts with many shared points, plus private reserves.
    count = 0
    for b in (1, 2, 4):
        for _ in range(10):
            labels = set(range(12))
            owners = {i: set(rng.sample(sorted(labels), rng.randint(2, 7)))
                      for i in range(20, 65)}
            for base in (0, 4, 8):
                for pair in pairs(range(base, base+4)):
                    for j in range(b+2):
                        owners[100+len(owners)] = set(pair)
            edges = {e(i, x) for x in owners for i in owners[x]}
            assert conflicts(labels | set(owners), edges) == edges
            left = set(owners)
            for quota in (1, b):
                used = defaultdict(list)
                order = sorted(left)
                rng.shuffle(order)
                for x in order:
                    options = [p for p in pairs(owners[x]) if len(used[p]) < quota]
                    if options:
                        used[rng.choice(options)].append(x)
                        left.remove(x)
                overlap = set().union(*(set(pairs(owners[x])) for x in left))
                assert all(len(used[p]) == quota for p in overlap)
            points = []
            for base in (0, 4, 8):
                for p in pairs(range(base, base+4)):
                    assert p in overlap
                    for x in used[p]:
                        assert p <= owners[x] and x not in left
                        points.append(x)
            assert len(set(points)) == len(points) == 18*b
            count += len(points)
    return count


if __name__ == "__main__":
    print(extraction())
    print("pair marginal checks", draws())
    print("simultaneous routes", allocation())
