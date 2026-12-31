"""Checks for ScalePayments.md. Small cuts and scalar profiles only."""
from fractions import Fraction
from itertools import combinations
from math import log, exp
from cut_rewiring import powers, edge


def charge(values, levels):
    # Allow different widths, hence the order of prices need not match
    # the order of the thresholds.
    levels = sorted(levels)
    previous = total = 0
    for i, (z, _) in enumerate(levels):
        k = max(price for _, price in levels[i:])
        assert sum(a >= z for a in values) >= k
        total += (z-previous)*k
        previous = z
    assert total <= sum(values)
    return total


def cut(c, links):
    # Independent exterior. The exact deletion cost for rank <= c-D
    # is |O|-(c-D) when positive. No Ramsey lower bound is assumed.
    base, outside = set(range(c)), set(range(len(links)))
    costs = [len(set().union(*j)) for j in links]
    trace = powers(base)
    levels = []
    paid = success = 0
    for t in powers(outside):
        tipped = set().union(*(links[x] for x in t))
        assert max(len(a) for a in trace if not any(e <= a for e in tipped)) <= c-len(t)
    for p in range(1, 5):
        for depth in range(c-len(outside)+1, c):
            # Test the actual residual sizes in the tail proof, even
            # when the coarser m=floor(c/2), u=2D would be vacuous.
            thresholds = []
            for t in powers(outside):
                if len(t) <= c-depth:
                    continue
                used, owners = set(), set()
                for x in sorted(t):
                    edges = [e for e in links[x] if not e & used]
                    matched = next((q for q in combinations(edges, p)
                                    if len(set().union(*q)) == 2*p), None)
                    if matched:
                        owners.add(x)
                        used.update(*matched)
                    if len(owners) == depth:
                        break
                if len(owners) == depth:
                    assert len(used) == 2*p*depth and p*depth > c-len(t)
                    success += 1
                    break
                m, u = c-len(used), c-len(t)+len(owners)
                lower = max(0, Fraction(m*(m-u), 2*u))
                union = set()
                for x in t-owners:
                    remain = [e for e in links[x] if not e & used]
                    assert len(remain) <= 2*p*costs[x]
                    union.update(remain)
                assert lower <= len(union)
                thresholds.append(lower/(2*p*c))
            else:
                z = min(thresholds)
                levels.append((z, len(outside)+depth-c))
                paid += z > 0
    charge(costs, levels)
    return paid, success


def controls(n):
    # Only the last block is needed for differences in the final window.
    b = lambda j: 3+int(j/log(j+exp(4)))
    hi = int(n/log(n))
    def scores(length):
        bill = 0
        weighted = harmonic = 0
        for j in range(1, hi+1):
            bill += b(j if j <= length else n-j+1)
            if j >= 2:
                harmonic += bill/(j*(j-1)*n)
            if n**.65 <= j <= n**.85 and j & (j-1) == 0:
                weighted += bill*log(n/j)/(n*j)
        return weighted, harmonic
    short, long = scores(int(n**.55)), scores(hi)
    assert short[1] < .886 and short[0] > long[0]
    return short, long


if __name__ == '__main__':
    # Orient a cycle toward the independent set {0,2}.
    oriented = [{edge(1, 0), edge(1, 2)}, {edge(3, 2), edge(3, 4)}, {edge(4, 0)}]
    bills, _ = cut(5, oriented)
    assert bills > 0
    # Consecutive owners tip disjoint edges of a base matching.
    links = [{edge(4*i, 4*i+1), edge(4*i+2, 4*i+3)} for i in range(3)]
    # A separate large successful assignment checked without subset search.
    d, p = 20, 16
    rows = [{edge(2*j, 2*j+1) for j in range(i*p, (i+1)*p)} for i in range(d)]
    assert len(set().union(*set().union(*rows))) == 2*d*p
    assert cut(12, links)[0] > 0
    assert charge([1, 1, 4, 8], [(1, 2), (2, 1), (3, 2), (4, 1), (8, 1)]) == 11
    print("Finite tail and contact accounting passed")
    print("Short and long (weighted, harmonic):", controls(4**9))
