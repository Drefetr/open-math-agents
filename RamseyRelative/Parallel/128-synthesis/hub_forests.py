"""Small physical and abstract checks of HubForests, no Ramsey-order search."""
from itertools import combinations, product
from random import Random

from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from joint_parts import cap
from return_joins import induced


def forest(P, pairs):
    groups = [{i} for i in P]
    kept = []
    for x, y in pairs:
        a, b = (next(s for s in groups if i in s) for i in (x, y))
        if a != b:
            a.update(b)
            groups.remove(b)
            kept.append((x, y))
    return kept


def check(g, h, Y):
    X = g[h]
    W = set(g)-X-{h}-Y
    R = {i: g[i] & W for i in X}
    hard = {(i, j) for i, j in combinations(X, 2) if j in g[i]
            and any(g[v] & R[i] and g[v] & R[j] for v in R[i] & R[j])}
    Z = min((S for S in subs(X) if all(i in S or j in S for i, j in hard)), key=len)
    P = X-Z
    pairs = [(i, j) for i, j in combinations(P, 2)
             if not any(g[u] & R[j] for u in R[i])]
    F = forest(P, pairs)
    out = induced(g, W)
    for s, (i, j) in enumerate(F, len(g)):
        out[s] = set()
        for v in R[i] | R[j]:
            edge(out, s, v)
    assert cap(out) <= cap(g)-1
    assert len(out) == len(W)+len(F)

    # Clear each specified arm and all remaining hard records.
    for x in X:
        paths = [{u, v} for u in R[x] for j in X-{x} for v in R[j] & g[u]]
        records = [{i, j, v, u, w} for i, j in hard if x not in (i, j)
                   for v in R[i] & R[j] for u in R[i] & g[v] for w in R[j] & g[v]]
        assert all(len(A) == 5 for A in records)
        hit = set()
        for A in paths+records:
            if not hit & A:
                hit.add(min(A))
        assert x not in hit
        for i, j in combinations(X-hit, 2):
            if x in (i, j):
                assert not any(g[u] & (R[j]-hit) for u in R[i]-hit)
            if j in g[i]:
                assert not any(g[v] & (R[i]-hit) and g[v] & (R[j]-hit)
                               for v in (R[i] & R[j])-hit)
    return len(F), len(hard), sum(bool(out[u] & out[v]) and not g[u] & g[v] & W
                                  for u, v in combinations(W, 2) if v in g[u])


def physical():
    rng = Random(151)
    stats = [0, 0, 0]
    for _ in range(100):
        g = graph(10, [])
        for i, j in combinations(g, 2):
            if rng.random() < .38 and not any(g[z] & g[i] & g[j] for z in g[i] & g[j]):
                edge(g, i, j)
        for h in (0, 1):
            Y = {v for v in set(g)-g[h]-{h} if rng.random() < .15}
            stats = [a+b for a, b in zip(stats, check(g, h, Y))]
    # A link edge with a common external tip nonisolated on both sides.
    bad = graph(6, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
                    (1, 4), (3, 4), (2, 5), (3, 5)])
    assert check(bad, 0, set())[1] == 1
    # Pair rows with shared points and restored exterior supports.
    g = graph(4, [(0, 1), (0, 2), (0, 3), (1, 2)])
    common = add(g)
    for i in (1, 2, 3):
        edge(g, common, i)
        u, v = add(g), add(g)
        edge(g, i, u)
        edge(g, i, v)
        edge(g, u, v)
    assert check(g, 0, set()) == (2, 0, 3)
    return stats


def kept_links(r):
    # Disjoint hard edges on the link, all kept, with one common
    # exterior veto edge at x. No path from the x row into other rows.
    h, x, p, q = range(4)
    G = graph(4, [(h, x), (x, p), (x, q), (p, q)])
    shores = {}
    for _ in range(r):
        i, j, v, u, w = [add(G) for _ in range(5)]
        for a, b in [(h, i), (h, j), (i, j), (i, v), (j, v),
                     (i, u), (j, w), (u, v), (w, v)]:
            edge(G, a, b)
        shores[i], shores[j] = p, q
    assert check(G, h, set())[1] == r
    new = induced(G, set(G)-{h, x})
    for i, v in shores.items():
        edge(new, i, v)
    assert all(not new[i] & new[v] for i, v in shores.items())
    assert cap(new) <= cap(G)-1
    if r == 1:
        old, bans = conflicts(G), conflicts(new)
        for S in subs(new):
            if not any(A <= S for A in bans):
                back = x if S & set(shores) else h
                assert not any(A <= S | {back} for A in old)
    return cap(G), cap(new)


def cycles():
    cases = strict = 0
    for F in subs(list(product(range(3), range(3, 6)))):
        if any(i != j and u != v and (i, v) in F and (j, u) in F
               for (i, u), (j, v) in combinations(F, 2)):
            continue
        pairs = sorted(F)
        Q = graph(len(F), [])
        for s, t in combinations(Q, 2):
            i, u = pairs[s]
            j, v = pairs[t]
            if i != j and u != v and (i, v) in pairs[:s]:
                edge(Q, s, t)
        assert triangle_free(Q)
        for A in subs(Q):
            if A and all(not Q[s] & A for s in A):
                chosen = [pairs[s] for s in A]
                assert len(forest(range(6), chosen)) == len(A)
                assert len(set().union(*chosen)) > len(A)
                strict += 1
        cases += 1
    return cases, strict


if __name__ == "__main__":
    print("forest sites, hard edges, restored supports", physical())
    print("kept-link caps", [kept_links(i) for i in (1, 2)])
    print("schedules and strict independent requests", cycles())
