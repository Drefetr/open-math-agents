"""Physical and combinatorial checks for TwinRows. No Ramsey search."""
from fractions import Fraction
from shared_relay_loss import edge, forbidden, induced, safe, subsets
from forced_link_returns import rounds


def cycle(n):
    return {(x, (x+1) % n) for x in range(n)}


def physical(n, h):
    # A comb tree. Build every switch level, using integer labels.
    E = sorted(cycle(n))
    m = len(E)
    p, w = -1, -2
    g = {}
    U = set(range(n*(h+1)))
    for v in U:
        edge(g, v, w)
        if v < n:
            edge(g, v, p)
        else:
            edge(g, v, -v-3)
    for j in range(h+1):
        for x, y in E:
            edge(g, j*n+x, j*n+y)
    fresh = iter(range(len(U), 10**6))
    levels = []
    for _ in range(n+3):
        options = [next(fresh) for _ in E]
        switches, paths = [], []
        for i in range(m-1):
            a, b = next(fresh), next(fresh)
            edge(g, a, b)
            edge(g, a, options[i])
            for o in options[i+1:]:
                edge(g, b, o)
            switches.append((a, b))
        for o, e in zip(options, E):
            for v in (set(range(n)) | {w})-set(e):
                a, b = next(fresh), next(fresh)
                edge(g, o, a)
                edge(g, a, b)
                edge(g, b, v)
                paths.append((o, a, b, v))
        levels.append((options, switches, paths))
    old = forbidden(g)
    H = induced(g, {p})
    for v in U-set(range(n)):
        edge(H, v % n, -v-3)
    F = forbidden(H)
    assert all(frozenset([v % n, -v-3]) in F for v in U-set(range(n)))
    assert all(frozenset([v, -v-3]) in F for v in U-set(range(n)))
    C = (n+3)*m*n+2+h*n
    # Independently optimise a physical level conditional on the base.
    options, switches, paths = levels[0]
    for base in subsets(set(range(n)) | {p, w}):
        if not safe(old, base):
            continue
        bonus = max(len(Q)+sum(not (g[a] & Q and g[b] & Q)
                                for a, b in switches)
                    + sum(o not in Q or v not in base for o, a, b, v in paths)
                    for Q in subsets(options))
        assert bonus == m*n-1+any(base-{p} <= set(e) for e in E)
        size = len(base)+(n+3)*bonus+h*n
        assert size <= C
        if p not in base:
            assert (size == C) == any(base == set(e) for e in E)
    for i, e in enumerate(E):
        D = {v for v in U if v % n in e}
        T = D | {-v-3 for v in U-D if v >= n}
        for options, switches, paths in levels:
            o = options[i]
            T.add(o)
            T.update(a if o not in g[a] else b for a, b in switches)
            T.update(b if q == o else a for q, a, b, v in paths)
        assert len(T) == C and T & U == D and safe(F, T) and safe(old, T)
        assert list(rounds(old, H, U, set(e)))[-1] == D
    if h:
        # Three-colour odd cycles by alternating except at the last vertex.
        col = [x % 2 for x in range(n-1)]+[2]
        J = {v: set(row) for v, row in H.items()}
        edge(J, p, -3)
        for c, site in enumerate([p, -3]):
            row = {v for v in U if col[v % n] == v//n+c}
            assert all(any(v % n in e for v in row) for e in E)
            for v in row:
                edge(J, v, site)
        new = forbidden(J)
        assert len(J) == len(g)+1 and F <= new
        assert all(len(e) == 2 and e & {p, -3} for e in new-F)


def row_test(n, E, h, chi):
    V = set(range(n))
    choices = [S for S in subsets(V) if all(not set(e) <= S for e in E)]
    # Track unions of columns for the two rows.
    pairs = {(frozenset(X), frozenset(Y)) for X in choices for Y in choices
             if X.isdisjoint(Y)}
    states = pairs
    for _ in range(h):
        states = {(a | x, b | y) for a, b in states for x, y in pairs}
    assert any(all(a & set(e) and b & set(e) for e in E)
               for a, b in states) == (chi <= h+2)


def weighted():
    # Nonidentical layers. Use exact rational local-minimum credits.
    n = 5
    E = cycle(n)
    req = {(e, c) for e in E for c in range(2)}
    layers = [E, {(0, 2), (1, 3)}, {(1, 4)}]*3
    credit, choices = [], []
    for L in layers:
        graph = {x: set() for x in range(2*n)}
        for x in range(n):
            edge(graph, x, x+n)
        for c in range(2):
            for x, y in L:
                edge(graph, x+c*n, y+c*n)
        a, eligible = {}, {}
        for r in req:
            (x, y), c = r
            points = {x+c*n, y+c*n}
            # Credit only a clique even if more hits are available.
            if y not in graph[x]:
                points = {min(points, key=lambda v: len(graph[v]))}
            eligible[r] = points
            a[r] = sum(Fraction(1, 1+len(graph[v])) for v in points)
        credit.append(a)
        choices.append([{r for r in req if S & eligible[r]} for S in subsets(graph)
                        if all(not graph[v] & S for v in S)])
    from math import prod
    potential = sum(prod(1-a[r] for a in credit) for r in req)
    assert potential < 1
    for j, opts in enumerate(choices):
        w = {r: prod(1-a[r] for a in credit[j+1:]) for r in req}
        paid = max(opts, key=lambda T: sum(w[r] for r in T & req))
        req -= paid
        assert sum(w[r] for r in req) <= potential
        potential = sum(w[r] for r in req)
    assert not req


if __name__ == "__main__":
    physical(5, 0)
    physical(5, 2)
    physical(7, 1)
    for n in (4, 5):
        for h in (0, 1):
            row_test(n, cycle(n), h, 2+n % 2)
    weighted()
    print("Twin rows: supports, caps, forced traces, thresholds and weights passed.")
