"""Small regressions for PrivatePivotRows.md with assertions enabled."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def labels(k):
    p = 3*k
    y = set(range(k))
    graph = {edge(i, p) for i in y}
    graph.update(edge(k+2*j, k+2*j+1) for j in y)
    graph.update(edge(i, k+2*j+(i == j)) for i in y for j in y)
    V = set(range(p+1))
    assert conflicts(V, graph) == graph
    family = safe(V, graph)
    assert max(map(len, family)) == k+1
    top = [S for S in family if len(S) == k+1]
    assert len(top) == 2**k+k
    avoiding = [S for S in top if p not in S]
    assert len(avoiding) == k
    for J in powers(y):
        residual = [S for S in avoiding if not S & J]
        assert len(residual) == k-len(J)
    return V, graph, p, y, avoiding


def incidence():
    k = 3
    V, graph, p, y, avoiding = labels(k)
    # Attach to independent vertical pairs, each with its original tip.
    start = max(V)+1
    petals = [edge(start+3*i, start+3*i+1) for i in range(k)]
    tips = [start+3*i+2 for i in range(k)]
    inc = [{0, 1}, {1}, {0, 2}]
    full = V | set(tips) | set.union(*(set(e) for e in petals))
    edges = graph.copy()
    triangles = set()
    for j, e in enumerate(petals):
        edges.add(e)
        for a in [tips[j]] + [i for i in y if j in inc[i]]:
            triangles.add(e | {a})
            edges.update(edge(a, v) for v in e)
    bad = conflicts(full, edges)
    assert bad == graph | triangles
    assert not any(all(edge(i, j) in edges for i, j in combinations(s, 2))
                   for s in combinations(full, 4))
    private = {}
    for S in avoiding:
        U = S | set(tips)
        i, = S & y
        private[i] = U
        for e in petals:
            assert all(not any(b <= U | {v} for b in bad) for v in e)
    assert len(set(private.values())) == k
    assert all(set(tips) <= U for U in private.values())
    for J in powers(y):
        reachable = {v for e in petals for v in e
                     if any(edge(i, v) in edges for i in J)}
        assert len(reachable) == 2*len(set().union(*(inc[i] for i in J)))
    assert all(edge(i, min(petals[i])) in edges for i in y)


def trimmed():
    # Each of two independent leaf pairs is a neighbourhood. After
    # deleting both centres retain just one of each pair as fixed row.
    x, p, q = 0, 1, 2
    V = set(range(9))
    graph = {edge(p, 3), edge(p, 4), edge(q, 5), edge(q, 6),
             edge(x, 7), edge(x, 8), edge(7, 8)}
    old = safe(V, graph)
    c = max(map(len, old))
    assert all({3, 5} <= S for S in old if len(S) == c)
    sites = {9: {3, 7}, 10: {3, 8}, 11: {5, 7}, 12: {5, 8}}
    base = V-{p, q}
    new = {e for e in graph if e <= base}
    new.update(edge(i, v) for i, row in sites.items() for v in row)
    new.update([edge(9, 12), edge(10, 11)])
    out = safe(base | set(sites), new)
    assert max(map(len, out)) == c
    assert any({9, 10} <= S for S in out)
    assert any({9, 11} <= S for S in out)
    assert len(base)+len(sites) == len(V)+2
    # Trimming gives no promise of restoring a pivot to a smaller set.
    assert any({9, 4} <= S for S in out)
    assert edge(p, 4) in conflicts(V, graph)


if __name__ == "__main__":
    for k in (1, 2, 4):
        labels(k)
    incidence()
    trimmed()
    print("Selector caps, private exteriors, incidence, and trimmed-site output passed.")
