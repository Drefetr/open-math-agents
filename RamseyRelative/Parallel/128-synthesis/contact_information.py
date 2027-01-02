"""Finite regressions for ContactInformation. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import exp, log
from coded_veto import subsets


def incidence():
    # Three sites on a path. Three old points, just one old edge.
    sites = range(3)
    old = range(3)
    bits = list(product(sites, old))
    conflicts = [{j for j, (w, y) in enumerate(bits)
                  if (v == w and {x, y} == {0, 1}) or
                     (x == y and abs(v-w) == 1)} for v, x in bits]
    degree = max(map(len, conflicts))
    law = {frozenset(a): Q(1, degree**len(a)) for a in subsets(len(bits))
           if all(not a & conflicts[i] for i in a)}
    z = sum(law.values())
    for a in law:
        law[a] /= z
    for target in subsets(len(bits)):
        p = sum(v for a, v in law.items() if not a & target)
        assert p <= exp(-len(target)/(4*degree))
    # Adaptively specify the missed locations of one old edge in row zero.
    # Every outcome must miss one of them. Charge conditional information
    # both when the reply is exact and when a tie uses a fair coin.
    for flip in (False, True):
        joint = Counter()
        for a, v in law.items():
            choices = sorted({0, 1}-a)
            if not flip:
                choices = choices[:1]
            for b in choices:
                joint[a, b] += v/len(choices)
        pi = {b: sum(v for (_, x), v in joint.items() if x == b)
              for b in (0, 1)}
        info = sum(float(v)*log(v/(law[a]*pi[b])) for (a, b), v in joint.items())
        cost = sum(-float(pi[b])*log(sum(v for a, v in law.items() if b not in a))
                   for b in pi)
        assert info+1e-12 >= cost >= 1/(4*degree)
    # A nonvacuous finite instance of (1), tested with independent sites.
    c, m, b = 200, 3, 150
    price = (b-2*m)/4-log(2*m*c)
    assert price > 0
    for a in range(m):
        # A fixed set of size c-a. Enumerate j, not the 2^(m*c) incidences.
        bound = sum(m**j*c**(j-1)*2.0**(-j*(b-j+1))
                    for j in range(a+1, m+1))
        assert bound <= exp(-price*(a+1))


def control():
    # Vertices 0 through 3 are the path, 4 and 5 are a and b.
    edges = [(0, 1), (1, 2), (2, 3), (4, 5), (5, 0), (5, 3)]
    choices = [a for a in subsets(6) if not any(x in a and y in a for x, y in edges)]
    assert max(map(len, choices)) == 3
    assert max(len(a) for a in choices if 4 not in a) == 2
    assert max(len(a) for a in choices if not a & {0, 3}) == 2
    u, n = 4, 2
    c = u+2*n
    for p in range(u+1):
        for selected in product(choices, repeat=n):
            if p and any(4 in a for a in selected):
                continue
            deficit = c-p-sum(map(len, selected))
            if p:
                assert u-p <= deficit
            else:
                missed = min(sum(x not in a for x, a in zip(word, selected))
                             for word in product((0, 3), repeat=n))
                assert missed+u-n <= deficit
    for word in product((0, 3), repeat=4):
        for x in word:
            a = {0, 2, 4} if x == 0 else {1, 3, 4}
            assert a in choices and a & {0, 3} == {x}


if __name__ == "__main__":
    incidence()
    control()
    print("Incidence avoidance, adaptive information, finite price and path control passed.")
