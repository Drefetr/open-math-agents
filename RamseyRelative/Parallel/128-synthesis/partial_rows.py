"""Local checks for PartialRows.md, without a Ramsey extremality oracle."""
from itertools import combinations
from cut_rewiring import conflicts, safe, edge, powers


def requests(v, g):
    bad = conflicts(v, g)
    feasible = safe(v, g)
    cap = max(map(len, feasible))
    tops = [s for s in feasible if len(s) == cap]
    active = {e for e in g if any(e <= s for s in tops)}
    trials = weight = clashes = 0
    for z in powers(v):
        h = v-z
        labels = {x for x in h if all(edge(x, i) not in bad for i in z)}
        rows = {x: set().union(*(e for e in active if e <= z and e | {x} in bad))
                for x in labels}
        for x in labels:
            assert rows[x] | {x} <= v
            assert not any(f <= rows[x] for f in bad)
        books = sum(sum(e <= rows[x] for x in labels) *
                    sum(i in rows[y] for y in labels)
                    for e in g if e <= z for i in z-e if e | {i} in bad)
        ordered = sum(e <= rows[x] and i in rows[y]
                      for x in labels for y in labels if x != y
                      for e in g if e <= z for i in z-e if e | {i} in bad)
        assert books == ordered
        weight += books
        for a in powers(labels):
            if any(e <= a for e in g):
                continue
            r = set().union(*(rows[x] for x in a))
            clashes += any(f <= r for f in bad)
            for d in powers(r):
                row = r-d
                if any(f <= row for f in bad):
                    continue
                # Every compatible maximum must give the claimed transfer.
                # A nonextremal input need not have such a maximum.
                new = max(v)+1
                out = g | {edge(new, i) for i in row}
                output_bad = conflicts(v | {new}, out)
                assert bad <= output_bad
                for t in tops:
                    if any(f <= t | {new} for f in output_bad):
                        continue
                    assert ((t & z)-d) | a in feasible
                    assert len(t & h) >= len(a)-len(d)
                    trials += 1
    return trials, weight, clashes


def split(s, t):
    owners = set(range(s))
    x = {i: set(range(s+i*t, s+(i+1)*t)) for i in owners}
    y = {i: {j+s*t for j in x[i]} for i in owners}
    left, right = set.union(*x.values()), set.union(*y.values())
    outside = left | right
    top = owners | {v+2*s*t for v in outside}
    g = {edge(u, v) for u in left for v in right}
    g.update(edge(i, v) for i in owners for v in x[i] | y[i])
    g.update(edge(v, v+2*s*t) for v in outside)
    bad = conflicts(top | outside, g)
    assert all(edge(v, v+2*s*t) in bad for v in outside)
    assert not any(f <= top for f in bad)
    b = min(y[0])
    rows = {i: [f-{i} for f in bad if i in f and f-{i} <= outside] for i in owners}
    for i in owners:
        assert set(rows[i]) == {edge(u, v) for u in x[i] for v in y[i]}
        chosen = [edge(u, v) for u, v in zip(sorted(x[i]), sorted(y[i]))]
        assert len(set().union(*chosen)) == 2*t
        if i:
            assert all(sum(edge(z, b) in g for z in p) == 1 for p in chosen)
        # Greedily reserve starts, first pairs and second leaf conflicts.
        resources = set()
        for p in chosen:
            start = min(p)
            leaf = start+2*s*t
            assert edge(start, leaf) in bad
            assert not resources & (p | {leaf})
            resources.update(p | {leaf})
    for i, j in combinations(owners, 2):
        for p in rows[i]:
            for q in rows[j]:
                assert any(f <= p | q and len(f) == 2 for f in bad)


if __name__ == "__main__":
    triangles = [(0, 1, 2), (0, 1, 4), (2, 3, 5)]
    graph = {edge(i, j) for tri in triangles for i, j in combinations(tri, 2)}
    result = requests(set(range(6)), graph)
    assert all(result)
    print("Compatible transfers, weighted counts, row clashes:", result)
    for s, t in [(2, 2), (3, 4), (5, 3)]:
        split(s, t)
    print("Whole reservations, bare clashes and split triangles passed.")
