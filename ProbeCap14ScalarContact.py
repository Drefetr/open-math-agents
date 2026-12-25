from collections import Counter
from itertools import combinations

def check(adj, cap, independent_set, expected):
    n = len(adj)
    assert all(v not in adj[v] and all(v in adj[w] for w in adj[v]) for v in adj)
    assert max(map(len, adj.values())) <= cap
    assert all(not adj[v] & adj[w] for v in adj for w in adj[v])  # triangle-free
    assert all(w in adj[v] or adj[v] & adj[w] for v, w in combinations(adj, 2))
    assert all(w not in adj[v] for v, w in combinations(independent_set, 2))
    costs = [2 * len(adj[v] & adj[w]) for v in adj for w in adj if w != v and w not in adj[v]]
    supply = sum(min(4, c) + max(0, c - 4) for c in costs)
    assert supply == 2 * sum(len(a) * (len(a) - 1) for a in adj.values())
    price = 28 * sum(max(0, len(a) - 10) for a in adj.values())
    budget = (n + 1) * (n - 27)
    degrees = sorted(Counter(map(len, adj.values())).items())
    assert (n, degrees, supply, price, budget) == expected
    print(n, degrees, supply, price, budget)

parts = [(t, i) for t in range(2) for i in range(14)]
check({v: {w for w in parts if v[0] != w[0]} for v in parts}, 14, parts[:14],
      (28, [(14, 28)], 10192, 3136, 29))
assert len(parts[:14]) == 14  # In a complete bipartite graph a safe set lies in one part.

base = [(t, i, j) for t in range(2) for i in range(5) for j in range(5)]
def edge(v, w):
    t, i, j = v
    u, k, l = w
    if t == u:
        return i == k and (j - l) % 5 in (1 + t, 4 - t)
    if t:
        return edge(w, v)
    return (l - j - i * k) % 5 == 0

assert all(sum(edge(v, w) for w in base) == 7 for v in base)
vertices = [(v, copy) for v in base for copy in range(2)]
# Keep two copies of each vertex except the second copy of three specified vertices.
vertices = [(v, c) for v, c in vertices if c == 0 or v not in base[:3]]
independent = [(v, c) for v, c in vertices if v[0] == 1 and v[2] in (0, 1)]
check({v: {w for w in vertices if edge(v[0], w[0])} for v in vertices}, 14, independent,
      (97, [(12, 1), (13, 36), (14, 60)], 33336, 9800, 6860))
assert len(independent) == 20
