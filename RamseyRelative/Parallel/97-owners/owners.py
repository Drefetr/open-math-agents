"""Owners for the fixed-root, fixed-deletion problem in README §§1–4.

G is a finite simple K4-free graph R given by {integer: set of neighbours}.
P is an ordered list of safe roots. X is a subset of the other vertices.
The caller supplies these hypotheses. No Ramsey or signing oracle is used.
"""


def edges(G, vertices):
    return {(u, v) for u in vertices for v in G[u] if u < v and v in vertices}


def marks(G, vertices):
    return {(u, v) for u, v in edges(G, vertices) if G[u] & G[v] & vertices}


def components(arrows):
    """Kosaraju, numbering components in topological order."""
    reverse = {v: [] for v in arrows}
    for u, targets in arrows.items():
        for v in targets:
            reverse[v].append(u)
    seen, order = set(), []
    for start in arrows:
        if start in seen:
            continue
        stack = [(start, False)]
        while stack:
            v, exiting = stack.pop()
            if exiting:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((w, False) for w in arrows[v])
    index = {}
    for k, v in enumerate(reversed(order)):
        if v in index:
            continue
        index[v] = k
        stack = [v]
        while stack:
            for w in reverse[stack.pop()]:
                if w not in index:
                    index[w] = k
                    stack.append(w)
    return index


def solve(G, P, X=(), *, all_links=False, incidence=False):
    """Return None or (rows, marked_spoke_ends, marked_old_edges).

    Each list of sets is indexed by position in P. By default this solves
    exact restoration and minimizes marks. incidence=True solves literal
    coverage only, with no cost or safety guarantee. With all_links=True
    apply the corresponding edge test even on ultimately bare link edges.
    """
    T = set(G).difference(P, X)
    base = marks(G, T)
    N = [G[x] & T for x in P]
    I = range(len(P))
    A = {(i, u, b): [] for i in I for u in N[i] for b in (0, 1)}
    hard = []

    def flip(p):
        i, u, b = p
        return i, u, 1-b

    def forbid(p, q, strict=True):
        A[p].append(flip(q))
        A[q].append(flip(p))
        if strict:
            hard.append((p, q))

    for i, x in enumerate(P):
        for u in N[i]:
            if not G[u] & G[x]:
                forbid((i, u, 0), (i, u, 0))
        for j in range(i):
            for u in N[i] & N[j]:
                forbid((i, u, 1), (j, u, 1))
                if P[j] in G[x]:
                    forbid((i, u, 0), (j, u, 0))
    for u, v in edges(G, T):
        groups = [i for i in I if u in N[i] and v in N[i]]
        for i in groups:
            shared = len(groups) > 1
            if shared or not incidence:
                forbid((i, u, 1), (i, v, 1), shared)
            if all_links or (u, v) in base:
                forbid((i, u, 0), (i, v, 0), incidence)

    c = components(A)

    def on(p):
        return c[p] >= c[flip(p)]

    if any(on(p) and on(q) for p, q in hard):
        return None
    rows = [{u for u in N[i] if on((i, u, 1))} for i in I]
    spoke = [{u for u in row if G[u] & row} for row in rows]
    if not incidence:
        assert spoke == [{u for u in rows[i] if on((i, u, 0))} for i in I]
    return rows, spoke, base.union(*(edges(G, row) for row in rows))
