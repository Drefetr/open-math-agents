"""Finite checks for PairedSites.md. Assertions must be enabled."""
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts


def base(cycles):
    edges = {edge(5*i+j, 5*i+(j+1) % 5)
             for i in range(cycles) for j in range(5)}
    edges.update(edge(5*i, 5*i+5) for i in range(cycles-1))
    link = {edge(2*i, 2*i+1) for i in range(5*cycles)}
    link.update(edge(2*i+b, 2*j+b) for i, j in edges for b in range(2))
    V = set(range(10*cycles))
    adj = {i: {j for j in V if edge(i, j) in link} for i in V}
    assert max(map(len, adj.values())) <= 5
    assert all(not adj[i] & adj[j] for i, j in link)
    return V, link, adj


def activation():
    # Verify actual forbidden sets in the linked model with two cycles.
    r = 2
    V, L, _ = base(r)
    x = len(V)
    graph = L | {edge(x, i) for i in V}
    expected = {e | {x} for e in L}
    tip = x
    for i in range(0, x, 2):
        for _ in range(r+1):
            tip += 1
            graph.update([edge(i, tip), edge(i+1, tip)])
            expected.add(frozenset((i, i+1, tip)))
    assert conflicts(set(range(tip+1)), graph) == expected
    # With x present, maximum independent link sets correspond to
    # partial bit assignments. Missing bits are coded as -1.
    def count(bits):
        return sum(b != -1 for b in bits)
    def ok(bits):
        return all(bits[i] == -1 or bits[i] != bits[j]
                   for i in range(10) for j in range(i+1, 10)
                   if edge(2*i, 2*j) in L)
    assert max(count(bits) for bits in product((-1, 0, 1), repeat=10)
               if ok(bits)) == 10-r


def rows():
    V, link, adj = base(1)
    tops = [{2*i+b for i, b in enumerate(bits)}
            for bits in product(range(2), repeat=5)]
    for B in powers(V):
        isolates = {i for i in B if not adj[i] & B}
        usable = any(not (T & isolates) and not any(e <= T & B for e in link)
                     for T in tops)
        # Every proper induced subset of the base cycle is bipartite.
        assert usable == (B != V)


def simultaneous():
    # C5 template. Give the three colours separate odd cycles as rows.
    # Use private, well separated balls for the five independent pairs.
    Q = set(range(5))
    sites = {edge(i, (i+1) % 5) for i in Q}
    V, L, adj = base(15)
    chosen = {i: set(range(10*k, 10*k+10))
              for i, k in enumerate([0, 1, 0, 1, 2])}
    stars = {}
    for index, (i, j) in enumerate((i, j) for i, j in combinations(Q, 2)
                                    if edge(i, j) not in sites):
        centres = {10*(5+2*index)+4, 10*(6+2*index)+4}
        stars[edge(i, j)] = centres
        for v in centres:
            chosen[i].add(v)
            chosen[j].update(adj[v])
    assert all(not chosen[i] & chosen[j] for i, j in sites)
    isolates = {i: {v for v in chosen[i] if not adj[v] & chosen[i]} for i in Q}
    for pair, centres in stars.items():
        excluded = set.union(*(isolates[i] for i in pair))
        assert all(({v} | adj[v]) <= excluded for v in centres)
        assert all(not e <= centres for e in L)
        # Both vertical pairs are lost in every compatible completion.
        assert all({v, v ^ 1} <= excluded for v in centres)


if __name__ == "__main__":
    activation()
    rows()
    simultaneous()
    print("Activation, all partial cycle rows and simultaneous star exclusions passed.")
