"""Small simultaneous trace and frozen-exclusion checks for RegionalLayers.md."""
from itertools import combinations, product
from collections import defaultdict
from cut_rewiring import conflicts, edge, powers


def check():
    labels = set(range(4))
    bases = [set(), set()]
    edges = set()
    contacts = {}
    # Different blocker costs on each layer. Each triangle supplies a
    # genuine pair blocker. The spare point is charged for reuse.
    for i, layer in enumerate(bases):
        for u in sorted(labels):
            row = {(i, u, j) for j in range(1+(i+u) % 2)}
            layer.update(row)
            contacts[i, u] = row
            edges.update(edge(u, x) for x in row)
            if (u+i) % 3 == 0:
                pair = {(i, u, 2), (i, u, 3)}
                edges.add(frozenset(pair))
                edges.update(edge(u, x) for x in pair)
                layer.update(pair)
                row.update(pair)
    vertices = labels | bases[0] | bases[1] | {"spare"}
    bad = conflicts(vertices, edges)
    cuts = {}
    for (i, u), row in contacts.items():
        blocks = [p-{u} for p in bad if u in p and p-{u} <= bases[i]]
        cuts[i, u] = next(t for t in powers(row) if all(t & p for p in blocks))
        assert cuts[i, u]
    def extend(i, a, z):
        live = {u for u in labels-z if not contacts[i, u] & z}
        selected = a & live
        kept = bases[i]-z-set().union(*(cuts[i, u] for u in selected))
        t = kept | selected
        assert not any(p <= t for p in bad)
        for x in sorted(vertices-t-z, key=str):
            if not any(p <= t | {x} for p in bad):
                t.add(x)
        assert live & t == selected and bases[i] & t == kept
        return len(t-{"spare"})
    patterns = [set(p) for p in combinations(labels, 2)]
    classes = defaultdict(list)
    for a in patterns:
        classes[tuple(extend(i, a, set()) for i in range(2))].append(a)
    assert max(map(len, classes.values())) >= 2
    tests = 0
    for z in product(bases[0], bases[1], labels):
        for a in patterns:
            for i in range(2):
                extend(i, a, set(z))
                tests += 1
    print("Depth classes:", len(classes), "frozen extensions:", tests)


if __name__ == "__main__":
    check()
