"""Replay the raw-budget obstruction with no graph-existence assumption.

The example graphs check deletion, including both orientations of a lost
edge, and inherited safety. They have fewer than 85 vertices.
"""
from itertools import combinations
from ProbeActiveScalar import allowance
from ProbeActiveScalarExamples import graph, circulant, tripartite_pure


def example(G):
    V = frozenset(range(len(G)))
    assert all(v not in G[v] and all(v in G[w] for w in G[v]) for v in V)
    assert all(not G[x] & G[y] & G[v] for v in V
               for x, y in combinations(G[v], 2) if x in G[y])
    bare = [frozenset(x for x in G[v] if not G[x] & G[v]) for v in V]

    def mass(S):
        return sum(len(S & G[v]) for v in S)

    def safe(T):
        return not any(T & bare[v] or any(T & G[u] & G[v] for u in T & G[v]) for v in T)

    trials = 0
    for order in (tuple(V), tuple(reversed(sorted(V)))):
        S = V
        while S:
            v = min((x for x in order if x in S), key=lambda x: len(G[x] & S))
            A = G[v] & S
            d = len(A)
            R = S - A - {v}
            lost = mass(S) - mass(R)
            assert 2 * mass(A) <= d*d
            assert 2 * lost >= 3*d*d
            assert lost + 49 >= 14*(1+d)
            assert safe(A)
            for y in V:
                T = R & G[y]
                assert safe(T) and safe(T | {v})
            trials += 1
            S = R
    return trials


def run():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    graphs = [graph(28, lambda i, j: (i < 14) != (j < 14))]
    graphs.extend(tripartite_pure(j, j, j, 0) for j in range(1, 8))
    graphs.extend(circulant(j) for j in range(2, 15))
    graphs.extend(tripartite_pure(*t) for t in [(6, 6, 7, 2), (5, 6, 8, 3), (4, 4, 9, 6)])
    print(len(graphs), "graphs,", sum(map(example, graphs)), "closed-neighbourhood deletions")
    checks = 0
    for d in range(15):
        for b in range(d + 1):
            assert max(0, 4*(84-d) - allowance(d, b, True)) >= 24*d - 104
            checks += 1
    margins = []
    for n in range(85, 14*17//2 + 1):
        lower = 24*(14*n - 595) - 104*n
        gap = lower - (n + 1)*(n - 27)
        assert gap == 452 + 54*(n - 85) + (n - 85)*(119 - n)
        margins.append((gap, n))
    print(checks, "degree bills,", len(margins), "orders, smallest (gap,n)", min(margins))


if __name__ == "__main__":
    run()
