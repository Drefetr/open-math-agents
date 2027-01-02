"""Check the palette installation on physical links and the event budgets."""
from itertools import combinations, product
from math import sqrt
from shared_relay_loss import edge, forbidden, induced, subsets, safe


def physical():
    # Three centres. Add a supported link edge and an isolated bare
    # neighbour per centre. The template uses all three centre pairs.
    g = {}
    A = set(range(3))
    classes = []
    pairs = []
    for i in range(3):
        x, y, z, w = range(3+4*i, 7+4*i)
        for v in (x, y, z):
            edge(g, i, v)
        for a, b in [(x, y), (x, w), (y, w)]:
            edge(g, a, b)
        classes.append([{x, z}, {y}])
        pairs.append((x, y))
    # A length-four path masks just one position of one cell.
    edge(g, 15, 3)
    edge(g, 15, 7)
    old = forbidden(g)
    H = induced(g, A)
    out = induced(H, set())
    cells = [(0, 0, 1, 0), (1, 1, 2, 0), (2, 1, 0, 1)]
    added = []
    for i, c, j, d in cells:
        for x, y in product(classes[i][c], classes[j][d]):
            if not H[x] & H[y]:
                edge(out, x, y)
                added.append(frozenset((x, y)))
    assert len(added) == 3+2+1
    F = forbidden(out)
    assert F == forbidden(H) | set(added)
    assert 7 not in out[3] and 9 in out[3]
    for T in subsets(out):
        if not safe(F, T):
            continue
        for i, c, j, d in cells:
            for x, y in product(T & classes[i][c], T & classes[j][d]):
                assert H[x] & H[y]
        free = {i for i in A if safe(old, T | {i})}
        assert safe(old, T | free)
    # Each type of excluded event can genuinely make a triangle.
    for contacts in [[(3, 7)], [(5, 7), (5, 8)], [(5, 9), (9, 13), (5, 13)]]:
        bad = induced(H, set())
        for x, y in contacts:
            edge(bad, x, y)
        assert any(bad[x] & bad[y] for x, y in contacts)
    # A full matching between every pair of two-colour links,
    # choosing opposite bits, forces a return in the pair-only test below.
    clean = induced(H, {15})
    for i, j in combinations(A, 2):
        for c in (0, 1):
            for x, y in product(classes[i][c], classes[j][1-c]):
                edge(clean, x, y)
    # Bare neighbours all in class zero can still coexist.
    # For the rank test restrict to the supported pairs only.
    small = induced(clean, {5, 9, 13})
    f = forbidden(small)
    assert all(any(safe(old, T | {i}) for i in A)
               for T in subsets(small) if safe(f, T))


def probabilities(ks):
    C = sum(ks)
    classes = [(i, c) for i, k in enumerate(ks) for c in range(k)]
    p = {frozenset((u, v)): 1/(32*max(sqrt(C), ks[u[0]], ks[v[0]]))
         for u, v in combinations(classes, 2) if u[0] != v[0]}
    ratio = C/(4*C)**4
    tuple_mass = ratio/(1-ratio)/(4*C)**4
    for e, pe in p.items():
        u, v = e
        load = tuple_mass
        for t in classes:
            if t in e:
                continue
            a, b = frozenset((u, t)), frozenset((v, t))
            if t[0] in (u[0], v[0]):
                load += 2*pe*p[a if a in p else b]
            else:
                load += 2*pe*p[a]*p[b]
        assert load <= pe/4


if __name__ == '__main__':
    physical()
    for ks in ([1, 1], [0, 1, 7, 2], [2]*8, [1, 10, 1, 2, 3, 4]):
        probabilities(ks)
    print("Palette recovery: partial cells, physical returns and dependency budgets passed.")
