"""Local and assembled checks. No Ramsey tables or large formula generation."""
from fractions import Fraction
from itertools import combinations, product
from repeated_opening import links
from exchange_circuits import subsets


def independent(X, edges):
    return all(i not in X or j not in X for i, j in edges)


cycle = [(i, (i+1) % 5) for i in range(5)]
pairs = [set(a) for a in combinations(range(5), 2) if independent(a, cycle)]
for allowed in subsets(range(3)):
    assert any(pair & {0, 1, 2} <= allowed for pair in pairs) == bool(allowed)


def counts(bits, t):
    # Every reachable row of the one-way threshold circuit.
    states = {(True,) + (False,)*t}
    for x in bits:
        states = {(True,)+q for prev in states for q in product((False, True), repeat=t)
                  if all(not q[j] or (prev[j+1] or prev[j]) and (prev[j+1] or x)
                         for j in range(t))}
    return any(q[t] for q in states)


for bits in product((0, 1), repeat=6):
    for t in range(1, 5):
        assert counts(bits, t) == (sum(bits) >= t)


def assembly():
    # Five labels, threshold three. Check all capacity-attaining traces by
    # independent block optimization conditional on a bit assignment.
    P = set(range(5))
    clauses = list(combinations(P, 3))
    edges = [(i, i+5) for i in P]
    edges += [(i+10, i+j) for i in P for j in (0, 15, 20)]
    for k, clause in enumerate(clauses):
        base = 25+5*k
        edges += [(base+i, base+j) for i, j in cycle]
        edges += [(base+i, x+5) for i, x in enumerate(clause)]
    z = 25+5*len(clauses)
    row = [(z, i+10) for i in P]
    assert all(not tips for tips in links(edges+row+cycle, set(range(z+1))).values())
    traces = []
    for T in subsets(P):
        fixed = T | {i+5 for i in P-T} | {z}
        blocks = [set(range(25+5*k, 30+5*k)) for k in range(len(clauses))]
        blocks += [{i+10, i+15, i+20} for i in P]
        if all(any(independent(fixed | set(a), edges+row) for a in combinations(B, 2))
               for B in blocks):
            traces.append(T)
    assert traces == [T for T in subsets(P) if len(T) >= 3]
    for U in subsets(P):
        split = list(product(U, P-U))
        assert any(independent(T, split) for T in traces)
    assert not any(independent(T, cycle) for T in traces)


def probability(n, E):
    good = 0
    for c in product(range(5), repeat=n):
        good += all((c[i]-c[j]) % 5 not in (1, 4) for i, j in E)
    return Fraction(good, 5**n)


assembly()
p3 = probability(3, list(combinations(range(3), 2)))
# Three triangles sharing distinct pairwise intersections, weight 1/2 each.
groups = [(0, 1, 3), (1, 2, 4), (2, 0, 5)]
edges = [e for group in groups for e in combinations(group, 2)]
joint = probability(6, edges)
assert joint**2 <= p3**3
print("Clause, counter, assembled split and overlapping-clique checks passed.", joint, p3)
