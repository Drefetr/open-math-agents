"""Local checks of StarPayment. No Ramsey-number search."""
from itertools import combinations
from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from marked_vertex_returns import safe


def layer(p, colours, links, coupled):
    P = set(range(p))
    B = P-{0, 1} if coupled else P
    g = graph(p, [])
    z = {}
    colour = {i: i for i in P}
    for i in sorted(B):
        z[i] = add(g)
        colour[z[i]] = i
        for j in P-{i}:
            edge(g, z[i], j)
    sites = [add(g) for _ in colours]
    colour.update(zip(sites, colours))
    for i, j in links:
        edge(g, sites[i], sites[j])
    if coupled:
        v = sites[0]
        nbr = set(g[v])
        assert colour[v] == 0 and all(colour[x] == 1 for x in nbr)
        for i in B:
            edge(g, v, i)
            for x in nbr:
                edge(g, x, z[i])
    assert all(colour[x] != colour[y] and not g[x] & g[y]
               for x in g for y in g[x])
    return g, colour, set(sites)


def check(p, a, colours, links, coupled, marked=False):
    g, colour, sites = layer(p, colours, links, coupled)
    ids = set(g)
    independent = [S for S in subs(ids) if all(not (g[x] & S) for x in S)]
    assert max(len(S & sites) for S in independent) == a
    cost = max(len(S)-len({colour[x] for x in S}) for S in independent)
    rows = {}
    for i in range(p):
        R = [add(g) for _ in range(a+1+marked)]
        if marked:
            edge(g, R[0], R[1])
        for x in ids:
            if colour[x] == i:
                for v in R:
                    edge(g, x, v)
        rows[i] = set(R)
    F = conflicts(g)
    # Maximize independently on private rows for every actual selection.
    assert all(len(e-ids) <= 2 for e in F)
    assert all(sum(bool(e & R) for R in rows.values()) <= 1 for e in F)
    C = sum(map(len, rows.values()))
    cap = 0
    for S in independent:
        best = len(S)
        represented = {colour[x] for x in S}
        for i, R in rows.items():
            best += max(len(U) for U in subs(R) if safe(F, S | U))
        assert best == len(S)+C-(a+1)*len(represented)
        if cost <= a:
            assert best <= C
        cap = max(cap, best)
    return len(independent), cost, cap-C


if __name__ == "__main__":
    cycle = [(i, (i+1) % 5) for i in range(5)]
    first = check(4, 2, [0, 1, 2, 3, 1], cycle, True, True)
    second = check(5, 2, list(range(5)), cycle, False)
    third = check(3, 3, [0, 1, 1, 0, 2, 1], [(0, 1), (2, 3), (4, 5)], True)
    bad = check(3, 2, [0, 1, 0, 1], [(0, 1), (2, 3)], False)
    assert [x[2] for x in [first, second, third, bad]] == [0, 0, 0, 1]
    print("independent selections, repetition cost, cap increase")
    print(first, second, third, bad)
