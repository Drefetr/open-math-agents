"""Exact symmetry reductions for RowHomomorphisms.md."""
from itertools import combinations, product
from math import comb
from cut_rewiring import powers, edge, safe


def check(F, b, graph):
    m = len(F)
    symbols = set.union(*F)
    assert symbols == set(range(len(symbols)))
    assert all(F)
    pairs = list(combinations(range(m), 2))
    assert graph == {edge(i, j) for i, j in pairs if not F[i] & F[j]}
    assert not any(all(edge(i, j) in graph for i, j in combinations(t, 2))
                   for t in combinations(range(m), 3))
    hitting = [z for z in powers(symbols) if all(z & row for row in F)]
    minimal = [z for z in hitting if not any(y < z for y in hitting)]
    r = b+1
    N = len(symbols)*2*r
    groups = [(len(z)*r, comb(2*r, r)**len(z)) for z in minimal]
    w = min(size for size, _ in groups)-b
    assert w >= 1
    # Selector multiplicities and the number of private path interiors
    # are calculated without materializing their Cartesian products.
    selectors = sum((N-size)*count for size, count in groups)
    q = comb(selectors, 2)-sum(comb(N-size, 2)*count for size, count in groups)
    assert max(w+N-size+q for size, _ in groups) == N+q-b
    # Check the elimination of every private path and the overlap floor.
    for left, right in product(range(2), repeat=2):
        assert max(i+j for i, j in product(range(2), repeat=2)
                   if not (left*i or i*j or j*right)) == 1-left*right
    bundles = [z for z in powers(range(2*r)) if len(z) == r]
    for j in range(2*r+1):
        assert min(len(z & set(range(j))) for z in bundles) == max(0, j-r)

    def depth(counts):
        paid = [sum(max(0, counts[x]-r) for x in z) for z in minimal]
        actual = max([N+q-b, N+q-sum(counts)] + [N+q-v for v in paid])
        return N+q-actual

    # The depth only depends on the count in each bundle. Every nonzero
    # row maps back to some target type. Intersecting types share a heavy
    # bundle and thus cannot be images of disjoint rows.
    for counts in product(range(2*r+1), repeat=len(symbols)):
        heavy = {x for x in symbols if counts[x] > r}
        assert (depth(counts) > 0) == any(row <= heavy for row in F)
    assert 2*(r+1) > 2*r
    for row in F:
        assert depth([2*r if x in row else 0 for x in symbols]) == b

    # Install the target itself on the canonical rows and optimize
    # the old part for each actual selection of new sites.
    independent = safe(set(range(m)), graph)
    assert max(map(len, independent)) <= b
    best = max(N+q+len(s)-depth([2*r if any(x in F[i] for i in s) else 0
                                for x in symbols]) for s in independent)
    assert best == N+q
    return best, m-2*b


def check_charges():
    # Five independent centres, five shared leaves and two private per centre.
    X = set(range(5))
    N = [{i, (i+1) % 5, 5+2*i, 6+2*i} for i in range(5)]
    leaves = set.union(*N)
    def best(J, required):
        return max(len(S) + len(leaves.difference(J, *(N[i] for i in S)))
                   for S in powers(X) if required <= S)
    c = best(set(), set())
    assert c == 15 and all(c-best(set(), {i}) == 3 for i in X)
    trimmed = [N[i]-{i} for i in X]
    for i in X:
        j = (i+1) % 5
        assert N[i] & N[j] == {j} and not trimmed[i] & trimmed[j]
        assert c-best(trimmed[i], set()) >= 3
    for B in powers(X):
        assert sum(len(N[i] & N[(i+1) % 5]) for i in B
                   if (i+1) % 5 in B) <= len(B)

    # Exact expected trimming loss and collision bound for a nonuniform law.
    rows = [N[0], N[0], *N[1:]]
    for m in range(2, 5):
        loss = sum(sum(map(len, draws))-len(set.union(*draws))
                   for draws in product(rows, repeat=m))
        pairs = sum(len(a & b) for a, b in product(rows, repeat=2))
        assert loss <= comb(m, 2)*pairs*len(rows)**(m-2)


if __name__ == "__main__":
    check_charges()
    # Complementary pairs on a pentagon represent another pentagon.
    F = [{i, (i+1) % 5} for i in range(5)]
    E = {edge(i, (i+2) % 5) for i in range(5)}
    c, extra = check(F, 2, E)
    assert extra == 1
    assert check([{0}, {1}], 2, {edge(0, 1)})[1] == -2
    assert check([{0}], 1, set())[1] == -1
    # Check (3) for the pentagon by independent-set inequalities.
    independent = safe(set(range(5)), E)
    for b in range(1, 6):
        val = max(sum(x) for x in product(range(b+1), repeat=5)
                  if all(sum(x[i] for i in z) <= b for z in independent))
        assert val == 5*b//2
    print("Depth, maps, full output cap and integral target values, charges and trimming passed.")
