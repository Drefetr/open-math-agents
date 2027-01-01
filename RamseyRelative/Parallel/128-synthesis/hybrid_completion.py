"""Exact finite tests of HybridCompletion. No Ramsey table required."""
from fractions import Fraction as F
from itertools import combinations, product

edges = [(0, 1), (1, 2), (2, 3), (3, 0), (3, 4), (4, 5)]
n = 6
# Labels are (R endpoint, T endpoint). 0 means an ordinary R omission.
labels = [(0, 0), (0, 1), (1, 2), (2, 3)]
rows = [{0, 1}, set(), {0}, set(), {1}, {2}]
cols = [set(), {0, 1}, {2}, {1, 3}, {0}, {2}]
initial = [{3}, {3}, {4}, {4}, {3}, set()]
r, s = 3, 3


def step(w, group, L):
    total = sum(w[i] for i in group)
    q = max(F(1, r), min(F(1), total / L))
    if q == 1:
        return [(q, w, True)]
    rest = set(group)
    classes = []
    for _ in range(s):
        for i in sorted(rest):
            adj = {j for j in rest if (min(i, j), max(i, j)) in edges}
            if sum(w[j] for j in adj) > total / s:
                assert not any(a in adj and b in adj for a, b in edges)
                classes.append(adj)
                rest -= adj
                break
        else:
            break
    cases = [(1-q, set(), False), (q/2, rest, True)]
    for h in range(s):
        cases.append((q/(2*s), classes[h] if h < len(classes) else set(), True))
    ans = []
    for prob, keep, paid in cases:
        v = [x if i not in group else x/prob if i in keep else F(0)
             for i, x in enumerate(w)]
        ans.append((prob, v, paid))
    assert sum(p for p, _, _ in ans) == 1
    for i in range(n):
        assert sum(p*v[i] for p, v, _ in ans) == w[i]
    def potential(v):
        return sum(v[i]*v[j] for i, j in edges)
    assert sum(p*potential(v) for p, v, _ in ans) <= potential(w)+L*total/s
    return ans


def trial(clear, L):
    U = [a-clear for a in rows]
    P = [p | (a & clear) for p, a in zip(initial, rows)]
    words = [{j: int(t in cols[i]) for j, (a, t) in enumerate(labels)
              if a not in clear and (a in U[i] or t in cols[i])}
             for i in range(n)]
    pi = [F(1, 2**len(x)) for x in words]
    def ratio(i, j):
        shared = words[i].keys() & words[j].keys()
        return 0 if any(words[i][h] != words[j][h] for h in shared) else 2**len(shared)
    B = sum(ratio(i, j) for i, j in edges)
    mass = potential = cost = start = F(0)
    theta = min(pi[i]/(2*r*s)**len(P[i]) for i in range(n))
    for bits in product(range(2), repeat=len(labels)):
        p = F(1, 2**len(bits))
        w = [F(all(bits[h] == v for h, v in word.items()))/pi[i]
             for i, word in enumerate(words)]
        for i, j in combinations(range(n), 2):
            if w[i]*w[j]:
                assert not any((a in U[i] and t in cols[j]) or
                               (a in U[j] and t in cols[i]) for a, t in labels)
        start += p*sum(w[i]*w[j] for i, j in edges)
        states = [(p, w, set())]
        for a in sorted(set.union(*P)):
            group = {i for i in range(n) if a in P[i]}
            states = [(prob*q, v, Q | ({a} if paid else set()))
                      for prob, z, Q in states for q, v, paid in step(z, group, L)]
        for prob, v, Q in states:
            assert all(theta*x <= 1 and (not x or P[i] <= Q) for i, x in enumerate(v))
            mass += prob*theta*sum(v)
            cost += prob*len(Q)
            potential += prob*theta**2*sum(v[i]*v[j] for i, j in edges)
    assert start == B and mass == theta*n
    assert cost <= F(len(set.union(*P)), r)+F(sum(map(len, P)), L)
    assert potential <= theta**2*(B+F(L*sum(map(len, P)), s))
    return ratio(0, 1)


if __name__ == "__main__":
    for L in (5, 41):
        assert trial(set(), L) == 0
        assert trial({0}, L) == 1
        trial({0, 1, 2}, L)
    print("PASS: joint orientation, revived edge, overlapping authorizations, moments")
