"""Verify the fixed positive certificates in README §2 with the standard library."""

from itertools import combinations


def verify(groups, free, edges, budget):
    vertices = set(free).union(*groups)
    assert len(vertices) == len(free) + sum(map(len, groups))
    assert all(len(e) == 2 and e <= vertices for e in edges)
    assert all(not any(e <= g for e in edges) for g in groups)
    assert not any(all(frozenset(e) in edges for e in combinations(t, 2))
                   for t in combinations(vertices, 3))
    seq = sorted(vertices)
    maxima = {}
    count = 0
    for mask in range(1 << len(seq)):
        chosen = {v for j, v in enumerate(seq) if mask & (1 << j)}
        if any(e <= chosen for e in edges):
            continue
        count += 1
        active = tuple(i for i, g in enumerate(groups) if chosen & g)
        maxima[active] = max(maxima.get(active, 0), len(chosen))
        assert len(chosen) <= len(active) + budget, (chosen, active)
    assert len(maxima) == 1 << len(groups)
    by_size = [max(m for k, m in maxima.items() if len(k) == i)
               for i in range(len(groups) + 1)]
    print(len(seq), len(edges), count, by_size)


def fixed():
    groups = [set(s) for s in ("012", "345", "678", "9ab")]
    free = set("pqrs")
    pairs = "04 13 25 08 16 27 1b 2a 38 56 4b 59 6a 79 8b pq rs"
    edges = {frozenset(e) for e in pairs.split()}
    for t, row in zip("pqrs", ("0367b", "1489a", "0157a", "23469")):
        edges.update(frozenset((t, v)) for v in row)
    for n in (3, 4):
        kept = free.union(*groups[:n])
        verify(groups[:n], free, {e for e in edges if e <= kept}, 2)


def cyclic(s, cost):
    width = cost + 1
    rows = [{(i, c) for c in range(width)} for i in range(s + 1)]
    edges = {frozenset(((i, c), (j, (c + 1) % width)))
             for i, j in combinations(range(s + 1), 2) for c in range(width)}
    edges.add(frozenset(((s, 0), (s, 1))))
    verify(rows[:-1], rows[-1], edges, cost)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    fixed()
    cyclic(5, 1)
    cyclic(5, 2)
