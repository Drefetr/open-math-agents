"""Deterministic checks for FixedBatches. No Ramsey data."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def parts(X, a):
    if not X:
        yield ()
        return
    v = min(X)
    for rest in combinations(X - {v}, a-1):
        group = frozenset((v, *rest))
        for tail in parts(X-group, a):
            yield (group,) + tail


def partition_test():
    for n, a, s in [(10, 2, 2), (12, 3, 2)]:
        P = set(range(n))
        J = [{0, 1}, {2, 3}, {4, 5}]
        total = bad = 0
        for pi in parts(P, a):
            total += 1
            bad += sum(any(e <= g for e in J) for g in pi) >= s
        bound = Fraction(comb(n//a, s))
        for i in range(s):
            bound *= Fraction(comb(a, 2)*len(J), comb(n-i*a, 2))
        assert 0 < Fraction(bad, total) <= bound < 1
        print("Partitions, failures and exact exposure bound:", total, bad, bound)


def links(n, E):
    N = [set() for _ in range(n)]
    for x, y in E:
        N[x].add(y)
        N[y].add(x)
    return N, {(x, y): N[x] & N[y] for x, y in E}


def checks():
    # Opposite edges of triangles and bare contacts, with incidental edges.
    P, T = set(range(4)), set(range(4, 10))
    E = [(0, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9),
         (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
    for i, t in enumerate([10, 11, 12, 10, 13]):
        E += [(4+i, t), (5+i, t)]
    N, tips = links(14, E)
    outside = set(range(10, 14))
    blockers = {}
    for x in P:
        blockers[x] = [{v} for v in N[x] & T if not N[x] & N[v]]
        blockers[x] += [{u, v} for (u, v), L in tips.items() if {u, v} <= T and x in L]
        assert blockers[x]
    tested = direct = incidental = 0
    for state in product(range(3), repeat=len(outside)):
        Z, D = [{x for x, t in zip(sorted(outside), state) if t == j} for j in (1, 2)]
        if any(not L-(P | Z) for e, L in tips.items() if set(e) <= T):
            continue
        U = D | Z
        lost = [e for e, L in tips.items() if L & U and L <= U | P and not set(e) & P]
        forbidden = set().union(*(tips[e] & P for e in lost))
        J = [{x, y} for u, v in lost for x in N[u] & P for y in N[v] & P if x != y]
        for pi in parts(P, 2):
            for g in pi:
                for A, B in product(*(blockers[x] for x in g)):
                    X = A | B
                    ok = all(L-(P | Z | D) for e, L in tips.items() if set(e) <= X)
                    passing = not (g & forbidden) and not any(e <= g for e in J)
                    assert not passing or ok
                    direct += bool(not ok and g & forbidden)
                    incidental += bool(not ok and not g & forbidden)
                    tested += 1
    assert direct and incidental
    print("Support decisions, direct and incidental failures:", tested, direct, incidental)


def running():
    rng = Random(151)
    n = 66
    E = [(u, v) for u, v in combinations(range(n), 2)
         if u % 3 != v % 3 and rng.random() < .6]
    _, lists = links(n, E)
    spent = dict.fromkeys(lists, Fraction(0))
    left = set(range(n))
    for _ in range(11):
        # Uncharged deletions between payments never reset a tip list.
        left -= set(rng.sample(sorted(left), 2))
        U = set(rng.sample(sorted(left), 4))
        for e, L in lists.items():
            if set(e) <= left and L & U:
                r = len((L & left)-U)
                spent[e] += Fraction(1, (r+1)**2)
        left -= U
    assert 1 < max(spent.values()) < 2
    print("Amortized edge charges passed over 11 rounds.")


if __name__ == "__main__":
    partition_test()
    checks()
    running()
