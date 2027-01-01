"""Finite moment checks for AgreementGroups. Exact probabilities, logs by tolerance."""
from fractions import Fraction as Q
from itertools import product
from math import log, isclose


def ent(x):
    return float(x)*log(x) if x else 0.0


def mean(law, f):
    return sum(p*f(row) for p, row in law)


def check(law, costs, factors):
    assert sum(p for p, _ in law) == 1
    for j, h in enumerate(costs):
        assert mean(law, lambda w: w[j]) == 1
        assert isclose(mean(law, lambda w: ent(w[j])), h, abs_tol=1e-11)
    for (i, j), z in factors.items():
        assert mean(law, lambda w: w[i]*w[j]) == z


def combine(first, second):
    return [(p*q, tuple(a*b for a, b in zip(x, y)))
            for p, x in first for q, y in second]


def experiment():
    # Users 0,1 prescribe the same two bits. User 2 prescribes only
    # the first. User 3 opposes the first and is outside both groups.
    words = [{0: 0, 1: 0}, {0: 0, 1: 0}, {0: 0}, {0: 1}]
    initial = [(Q(1, 4), tuple(Q(2**len(word)) if all(bits[i] == val
                for i, val in word.items()) else Q(0) for word in words))
               for bits in product(range(2), repeat=2)]
    orig = [len(w)*log(2) for w in words]
    check(initial, orig, {(0, 1): 4, (1, 2): 2, (1, 3): 0})
    for z in (Q(0), Q(2, 3), Q(1)):
        # The compatible path 0-1-2 has shores {0,2}, {1}.
        flip = [(Q(1, 2), (1+x, 1-x, 1+x, Q(1))) for x in [z, -z]]
        h = (ent(1+z)+ent(1-z))/2
        check(flip, [h, h, h, 0],
              {(0, 1): 1-z*z, (1, 2): 1-z*z, (1, 3): 1,
               (0, 2): 1+z*z})  # ignoring a light chord would inflate it
        for rho, v in [(Q(1, 2), Q(3, 5)), (Q(1, 4), Q(1, 3))]:
            q = v*v/rho
            # The second group contains only 0,1. Use unequal inclusion.
            a = Q(1, 3)
            b = (1-v)/(1-q)
            soft = [(q, (v/q, v/q, Q(1), Q(1))),
                    ((1-q)*a, (b/a, Q(0), Q(1), Q(1))),
                    ((1-q)*(1-a), (Q(0), b/(1-a), Q(1), Q(1)))]
            charges = [v*log(v/q)+(1-v)*log(b/x) for x in (a, 1-a)]+[0, 0]
            check(soft, charges, {(0, 1): rho, (1, 2): 1})
            joint = combine(combine(initial, flip), soft)
            costs = [x+y+w for x, y, w in zip(orig, [h, h, h, 0], charges)]
            factors = {(0, 1): 4*(1-z*z)*rho, (1, 2): 2*(1-z*z), (1, 3): 0}
            check(joint, costs, factors)
            for cap in (2, 5, 11, 31):
                for j, cost in enumerate(costs):
                    lost = mean(joint, lambda w: w[j] if w[j] > cap else 0)
                    assert lost <= (cost+0.368)/log(cap)
                for (i, j), bound in factors.items():
                    assert mean(joint, lambda w: w[i]*w[j] if
                                max(w[i], w[j]) <= cap else 0) <= bound
    print("PASS: overlapping groups, opposite words, chord inflation, charges, truncation")


def matrix_checks():
    # Equality in (6) for equal edge gains on a clique or balanced biclique.
    # The Gram rows are scaled simplex vectors or opposite signs. The dual
    # matrix is a multiple of the all-ones matrix or the signless Laplacian.
    for n in (4, 8, 16):
        signs = [(-1)**i for i in range(n)]
        for clique in (True, False):
            edges = [(i, j) for i in range(n) for j in range(i)
                     if clique or signs[i] != signs[j]]
            p = Q(1, len(edges))
            y = Q(1, n*(n-1)) if clique else Q(1, n)
            slack = Q(7, 3)
            K = [[2*slack*(Q(n*int(i == j)-1, n-1) if clique
                           else signs[i]*signs[j]) for j in range(n)] for i in range(n)]
            A = [[y if i == j else p/2 if (max(i, j), min(i, j)) in edges else 0
                  for j in range(n)] for i in range(n)]
            assert all(sum(A[i][k]*K[k][j] for k in range(n)) == 0
                       for i in range(n) for j in range(n))
            assert all(K[i][j] == -2*n*slack*y for i, j in edges)
            for cut in range(n+1):
                mass = sum(p for i, j in edges if j < cut <= i)
                assert n*y >= 2*mass-1
    print("PASS: Gram and diagonal dual equality, edge normalization, cut signs")


if __name__ == "__main__":
    experiment()
    matrix_checks()
