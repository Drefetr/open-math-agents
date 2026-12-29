"""Two-copy row clauses. Vertices are hashable, R is a dict of neighbour sets.

Inputs P and X are disjoint, P is intrinsically safe, R is simple and K4-free.
Use mode='raw' only for diagnostic comparison. The default 'all' is sufficient.
In 'support' pass a set of frozenset pairs of old edges permitted to be
unsupported. They must have no witness in T and no site may restore them.
Literal k > 0 refers to keys[k-1], literal -k to its negation.
"""
from itertools import combinations, product


def pairs(vertices, graph):
    for u, v in combinations(vertices, 2):
        if v in graph[u]:
            yield u, v


def formula(R, P, X=(), mode="all", skip=frozenset()):
    assert mode in ("all", "support", "raw")
    T = R.keys() - set(P) - set(X)
    N = {i: R[i] & T for i in P}
    assert not skip or mode == "support"
    for edge in skip:
        u, v = edge
        assert edge <= T and v in R[u] and not (T & R[u] & R[v])
    key = [(i, b, u) for i in P for b in range(2) for u in N[i]]
    a = {k: j for j, k in enumerate(key, 1)}
    C = set()

    def add(l, r):
        if l != -r:
            C.add((min(l, r), max(l, r)))

    for i in P:
        for b in range(2):
            row = {u: a[i, b, u] for u in N[i]}
            for u in N[i]:
                if not (R[i] & R[u]):
                    add(row[u], row[u])
            for u, v in pairs(N[i], R):
                if frozenset((u, v)) in skip:
                    add(-row[u], -row[v])
                    continue
                add(row[u], row[v])
                if mode != "raw":
                    for w in N[i] & R[u]:
                        add(-row[w], row[v])
                    for w in N[i] & R[v]:
                        add(-row[w], row[u])
    for i, j in combinations(P, 2):
        for u in N[i] & N[j]:
            for b in range(2):
                add(-a[i, b, u], -a[j, 1-b, u])
                if j in R[i]:
                    def block(k):
                        yield a[k, b, u]
                        if mode != "raw":
                            for w in N[k] & R[u]:
                                yield -a[k, b, w]
                    for l, r in product(block(i), block(j)):
                        add(l, r)
    return key, C


def conflict(key, clauses):
    """Return two paths between complementary literals or None. No solver."""
    adj = {s * j: set() for j in range(1, len(key) + 1) for s in (1, -1)}
    for a, b in clauses:
        adj[-a].add(b)
        adj[-b].add(a)

    def path(start):
        prev = {start: None}
        queue = [start]
        for u in queue:
            if u == -start:
                out = []
                while u is not None:
                    out.append(u)
                    u = prev[u]
                return out[::-1]
            for v in adj[u]:
                if v not in prev:
                    prev[v] = u
                    queue.append(v)
        return None

    for j in range(1, len(key) + 1):
        p = path(j)
        if p and (q := path(-j)):
            return p, q
    return None
