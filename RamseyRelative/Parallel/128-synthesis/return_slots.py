"""Finite checks for ReturnSlots.md. Run with Python assertions enabled."""
from itertools import combinations


def subsets(vertices):
    for k in range(len(vertices) + 1):
        for part in combinations(vertices, k):
            yield frozenset(part)


def independent(vertices, edges):
    return all(not e <= vertices for e in edges)


def edge(i, j):
    return frozenset((i, j))


def verify_losses():
    # Enumerate the entire safe table of the private-leaf graph on a pentagon.
    centres = set(range(5))
    cycle = {edge(i, (i + 1) % 5) for i in centres}
    corona = cycle | {edge(i, i + 5) for i in centres}
    safe = [s for s in subsets(range(10)) if independent(s, corona)]
    for indices in subsets(centres):
        banned = {i + 5 for i in indices}
        loss = 5 - max(len(s) for s in safe if s.isdisjoint(banned))
        alpha = max(len(t) for t in subsets(indices) if independent(t, cycle))
        assert loss == len(indices) - alpha


def verify_example():
    # Four matching edges, four opened vertices, three extra exterior vertices.
    blocks = [{8 + 2*i, 9 + 2*i} for i in range(4)]
    exterior = set(range(19))
    old = set(range(19, 23))
    base = {edge(i, i + 8) for i in range(8)} | {edge(2*i, 2*i+1) for i in range(4)}
    triangle = frozenset((16, 19, 20))
    edges = base | {edge(19+i, v) for i in range(4) for v in blocks[i]}
    edges |= {edge(q, 17 if q == 19 else 18) for q in old}
    edges |= {edge(i, j) for i, j in combinations(triangle, 2)}
    triangles = [frozenset(t) for t in combinations(exterior | old, 3)
                 if all(edge(i, j) in edges for i, j in combinations(t, 2))]
    assert triangles == [triangle]
    bare = {e for e in edges if not e <= triangle}

    # Enumerate every exterior independent set by extending one vertex at a time.
    safe = [frozenset()]
    for v in sorted(exterior):
        safe += [t | {v} for t in safe if all(edge(v, w) not in base for w in t)]
    assert max(map(len, safe)) == 11
    for a in subsets(old):
        contacts = {v for v in exterior if any(edge(q, v) in bare for q in a)}
        assert max(len(t) for t in safe if t.isdisjoint(contacts)
                   and not triangle <= (t | a)) + len(a) <= 11

    q_edges = {edge(i, j) for i, j in combinations(range(13), 2)
               if (i - j) % 13 in {1, 5, 8, 12}}
    assert all(sum(e <= set(t) for e in q_edges) < 3
               for t in combinations(range(13), 3))
    assert all(not independent(set(t), q_edges) for t in combinations(range(13), 5))
    labels = [0, 2, 4, 6]
    assert independent(set(labels), q_edges)
    sites = set(range(13)) - set(labels)
    rows = {s: set().union(*(blocks[i] for i, label in enumerate(labels)
                            if edge(s, label) in q_edges)) for s in sites}
    assert all(independent(row, base) for row in rows.values())
    assert all(rows[i].isdisjoint(rows[j]) for i, j in q_edges if {i, j} <= sites)
    tested = 0
    for a in subsets(sites):
        if independent(a, q_edges):
            contacts = set().union(*(rows[s] for s in a))
            assert max(len(t) for t in safe if t.isdisjoint(contacts)) + len(a) <= 11
            tested += 1
    print(len(safe), "exterior selections,", tested, "independent site choices")


if __name__ == "__main__":
    verify_losses()
    verify_example()
