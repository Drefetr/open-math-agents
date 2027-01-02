"""Finite checks for PairPaths. No search over caps."""
from itertools import product, combinations
from collections import Counter
from cyclic_sites import install, incidence


def sampling():
    # All affine maps of a three-edge path over F2. Test raw probabilities
    # and the veto separately (the theorem uses larger q for edge retention).
    images = list(product(range(2), repeat=2))
    counts = Counter()
    for a, b, c, d in product(images, repeat=4):
        def meet(point, line):
            return (point[1]-point[0]*line[0]-line[1]) % 2 == 0
        raw = [meet(a, b), meet(c, b), meet(c, d)]
        for j in range(1, 4):
            counts[j] += all(raw[:j])
        if all(raw) and a != c and b != d:
            assert not meet(a, d)
    assert counts == {1: 128, 2: 64, 3: 32}
    return counts


def test(q, private):
    # Use one endpoint per initial doubled site. Ignoring its dummy mate
    # leaves exactly the singleton schedule in the paper.
    edges = sorted(incidence(q))
    s = q*q
    labels = range(2*s)
    pairs = [(i, j) for i, j in combinations(labels, 2) if i//s == j//s]
    rows = [{('pendant', i)} for i in labels]
    for i, j in pairs:
        point = (i, j) if private else ('shore', i//s)
        rows[i].add(point)
        rows[j].add(point)
    assert all(rows[i].isdisjoint(rows[j]) for i, j in edges)
    adj, unions, history = install(
        [r for row in rows for r in (row, set())],
        [(2*i, 2*j) for i, j in edges])
    sites = {2*i for i in labels} | {z for _, _, z in history}
    collisions = set()
    for x in sites:
        assert not any(adj[x] & adj[y] & sites for y in adj[x] & sites)
        for y in adj[x] & sites:
            collisions.update(unions[x] & unions[y])
    assert len(collisions) == (2*s*q*(q-1)//2 if private else 2)
    assert all((unions[x]-collisions).isdisjoint(unions[y]-collisions)
               for x in sites for y in adj[x] & sites)
    if private:
        assert len(collisions) >= 2*len(edges)-2*s
    return len(edges)-len(collisions)


if __name__ == "__main__":
    print(sampling())
    for q in (2, 3, 5, 7):
        print(q, "net gains (shared, private)", test(q, False), test(q, True))
