"""Checks for PivotRows.md. No enumeration of Ramsey extremizers."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def restoration():
    x = 0
    old = set(range(14))
    N = set(range(1, 6))
    gates = {7, 8}
    graph = {edge(x, v) for v in N}
    graph.update(edge(u, v) for u, v in [
        (1, 2), (1, 6), (2, 6), (7, 4), (7, 9), (7, 10), (9, 10),
        (7, 11), (7, 12), (11, 12), (8, 12), (8, 13), (5, 13)])
    adj = {u: {v for v in old if edge(u, v) in graph} for u in old}
    paid = gates | (adj[7] & adj[8]) | (N & (adj[7] | adj[8]))
    assert paid == {4, 7, 8, 12}
    rows = {u: adj[u]-paid for u in gates}
    allowed = {u: {v for v in N if not adj[v] & rows[u]} for u in gates}
    assert 5 not in allowed[8]
    base = old-paid
    rest = {e for e in graph if e <= base}
    original = conflicts(old, graph)
    assert edge(9, 10) in conflicts(base, rest) and edge(9, 10) not in original
    assert frozenset({7, 11, 12}) in original
    sites = {14: 7, 15: 7, 16: 8}
    extra = {14: {1}, 15: {2, 4}, 16: {3}}
    assert all(extra[i] <= allowed[u] for i, u in sites.items())
    out = rest | {edge(14, 16)}
    for i, u in sites.items():
        out.update(edge(i, v) for v in (rows[u] | extra[i])-paid)
    vertices = base | set(sites)
    bad = conflicts(vertices, out)
    assert not any(all(edge(i, j) in out for i, j in combinations(B, 2))
                   for B in combinations(vertices, 4))
    assert edge(9, 10) not in bad
    assert edge(14, 11) in bad and edge(15, 11) in bad
    assert edge(14, 16) in bad
    seen = set()
    for S in safe(vertices, out):
        I = S & set(sites)
        used = {sites[v] for v in I}
        restored = (S & base) | used
        assert not any(f <= restored for f in original)
        seen.add((len(I), len(used)))
        # With 6 retained the active star of 1 includes 2. The
        # two same-colour sites jointly exclude both endpoints.
        if {14, 15, 6} <= S:
            assert not S & {1, 2}
    assert {(2, 1), (2, 2)} <= seen


def paths():
    # Two branches with different available sets. Codegrees are
    # unrestricted here. Only the path quantifiers are being tested.
    x, p, y, z = range(4)
    left, right = {4, 5}, {6, 7}
    A, B = {8, 9, 10}, {11, 12, 13}
    N = left | right
    twin = 14
    V = set(range(15))
    graph = {edge(x, u) for u in N} | {edge(p, y), edge(p, z)}
    graph |= {edge(twin, y), edge(twin, z)}
    graph |= {edge(y, u) for u in left} | {edge(z, u) for u in right}
    graph |= {edge(a, v) for a in A for v in right | B}
    graph |= {edge(a, v) for a in B for v in left}
    bad = conflicts(V, graph)
    assert bad == graph
    choices = safe(V, graph)
    c = max(map(len, choices))
    d = c-max(len(T) for T in choices if x in T)
    assert d > 0
    patterns = {T-N for T in choices if p in T and len(T) > c-d/4}
    assert patterns == {frozenset(A | {p, twin}), frozenset(B | {p, twin})}
    available = [{u for u in N if not any(e <= U | {u} for e in bad)}
                 for U in patterns]
    assert left in available and right in available
    for payment in powers({y, z}):
        if len(payment) <= 1:
            reachable = {v for v in N if any(edge(u, v) in graph
                                              for u in {y, z}-payment)}
            assert max(len(reachable & W) for W in available) > 1
    assert all(not (W & left and W & right) for W in available)
    assert len({4, y, 6, z}) == 4 and {edge(4, y), edge(6, z)} <= graph


if __name__ == "__main__":
    restoration()
    paths()
    print("Simultaneous restoration, lost and restored tips, conditional paths passed.")
