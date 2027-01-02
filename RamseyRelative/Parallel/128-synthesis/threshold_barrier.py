"""Finite checks for ThresholdBarrier. No Ramsey search or asymptotic inference."""
from itertools import combinations


def subsets(points):
    points = sorted(points)
    for k in range(len(points) + 1):
        for part in combinations(points, k):
            yield set(part)


def independent(points, edges):
    return all(u not in points or v not in points for u, v in edges)


def check(c, widths):
    a, b = set(range(c)), set(range(c, 2*c))
    holes, groups, rows, types, edges = [], [], {}, [], []
    x, y = 0, c
    for left, right in widths:
        l, r = set(range(x, x+left)), set(range(y, y+right))
        holes.append((l, r))
        pairs = [{i, j} for i, j in zip(sorted(l), sorted(r))]
        groups.extend(pairs)
        x, y = x+left, y+right
        u = 2*c + len(rows)
        if len(pairs) == 1:  # K2 minus one anchor
            rows[u] = pairs[0]
            types.append({u})
        else:  # C5 minus two independent anchors
            assert len(pairs) == 2
            rows.update({u: pairs[0] | pairs[1], u+1: pairs[0], u+2: pairs[1]})
            edges.append((u+1, u+2))
            types.append({u, u+1, u+2})
    assert x <= c and y <= 2*c
    assert len(groups) + max(i+j for i, j in widths) <= c
    old = [(i, j) for i in a for j in b
           if not any(i in l and j in r for l, r in holes)]
    contacts = [(u, v) for u in rows for v in rows[u]]
    graph = old + edges + contacts
    assert all(independent(set(z), graph) or
               sum(i in z and j in z for i, j in graph) < 3
               for z in combinations(a | b | set(rows), 3))
    choices = [(j, set().union(*(rows[u] for u in j)))
               for j in subsets(rows) if independent(j, edges)]
    top = 0
    for t in subsets(a | b):
        pure = t <= a or t <= b
        assert independent(t, old) == (pure or any(t <= l | r for l, r in holes))
        if not independent(t, old):
            continue
        assert sum(not (t & p) for p in groups) <= c-len(t)
        for j, seen in choices:
            assert len(t & seen) >= len(j) - (c-len(t))
            top = max(top, len(j) + len(t - seen))
    assert top == c
    ramsey = [0, 2, 5]
    for side in (a, b):
        for j in subsets(rows):
            seen = side & set().union(*(rows[u] for u in j))
            if len(seen) <= 2:
                assert len(j) + len(seen) <= ramsey[len(seen)]
    for sites, (l, r) in zip(types, holes):
        small = min(len(l), len(r))
        for shore in (l, r):
            if len(shore) == small:
                assert len(sites) + small == ramsey[small]
                assert max(len(j) for j in subsets(sites | shore)
                           if independent(j, graph)) == small
    print(widths, "cap", top, "optimal gain", len(rows))


if __name__ == "__main__":
    check(7, [(2, 2), (1, 2)])
    check(8, [(2, 2), (2, 2)])
