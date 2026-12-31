"""Finite regressions for OmissionCover.md. Standard library only."""
from itertools import combinations, product
from fractions import Fraction


def subsets(a):
    for i in range(len(a) + 1):
        for s in combinations(a, i):
            yield frozenset(s)


def moments():
    # One seeded bin, including overlapping petals and diagonal terms.
    for r in range(1, 4):
        petals = list(map(frozenset, combinations(range(5), r)))
        weights = dict(zip(petals, range(1, len(petals) + 1)))
        for n in (2, 4):
            samples = [sum(w for p, w in weights.items()
                           if all(labels[i] == 0 for i in p))
                       for labels in product(range(n), repeat=5)]
            assert sum(samples) * n**r == len(samples) * sum(weights.values())
            variance = Fraction(sum(x*x for x in samples), len(samples))
            variance -= Fraction(sum(weights.values()), n**r)**2
            expanded = sum(w * sum((n-1)**len(t) * sum(
                v for u, v in weights.items() if t <= u)
                for t in subsets(p) if t) for p, w in weights.items())
            assert variance * n**(2*r) == expanded
    for q in range(1, 32):
        assert 4*((1 + Fraction(1, 64*q*q))**q - 1) < Fraction(1, 8)


def conflicts(vertices, edges):
    triangles = [frozenset(t) for t in combinations(vertices, 3)
                 if all(frozenset(e) in edges for e in combinations(t, 2))]
    assert not any(all(frozenset(e) in edges for e in combinations(t, 2))
                   for t in combinations(vertices, 4))
    return triangles + [e for e in edges if not any(e <= t for t in triangles)]


def slots():
    # Two triangles with a leaf at each tip, and an isolate. The row takes a supported
    # pair from each triangle and the isolate. Full price three.
    old = set(range(7)) | {11, 12}
    edges = {frozenset(e) for a in (range(3), range(3, 6))
             for e in combinations(a, 2)}
    edges.update((frozenset((2, 11)), frozenset((5, 12))))
    row = {0, 1, 3, 4, 6}
    blockers = [{0, 1}, {3, 4}, {6}]
    forbidden = conflicts(old, edges)
    safe = [u for u in subsets(old) if not any(t <= u for t in forbidden)]
    cap = max(map(len, safe))

    def answers(u, j):
        return not any(t <= u & j for t in blockers)

    p = cap - max(len(u) for u in safe if answers(u, row))
    assert p == 3
    count = 0
    for left in subsets(row):
        right = row - left
        if any(answers(u, left) + answers(u, right) > cap-len(u)
               for u in safe):
            continue
        # C5 with labels at 0 and 2. Sites 1,3,4 and one full site.
        new = edges | {frozenset((8, 9))}
        for i, j in enumerate((row, right, left, row), 7):
            new.update(frozenset((i, v)) for v in j)
        bad = conflicts(range(13), new)
        assert max(len(u) for u in subsets(range(13))
                   if not any(t <= u for t in bad)) <= cap
        count += 1
    assert count == 14
    return count


if __name__ == "__main__":
    moments()
    print("Petal second moments verified. Valid marked layouts:", slots())
