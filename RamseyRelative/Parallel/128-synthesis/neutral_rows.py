"""Check repeated rows by literal reachability and direct graph installation."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe
from two_tables import subsets


def cliques(G):
    return {e for e in G if not G[e]} | {e | {v} for e in G for v in G[e]}


def data(V, edges, J, Y):
    U = V-J-Y
    G = links(edges, V)
    H = links(edges, U)
    P = {x for e in G if e & J for x in e & U}
    F, E, avoid = set(), set(), set()
    for c in cliques(G):
        if c <= P:
            avoid.add(c)
        if c & Y or not c & J:
            continue
        trace = c & U
        if len(trace) == 1:
            F.update(trace)
        elif H[trace]:
            E.add(trace)
    arcs = set()
    for e in H:
        if e <= P:
            for a, b in (tuple(e), tuple(reversed(tuple(e)))):
                arcs.add(((a, 1), (b, 0)))
                if e in E:
                    arcs.add(((a, 0), (b, 1)))
    return P, F, avoid, arcs


def close(P, arcs, sources, cut=frozenset()):
    S = sources-cut
    while True:
        new = {v for u, v in arcs if u in S}-S-cut
        if not new:
            break
        S |= new
    if any((x, 1-i) in S for x, i in sources):
        return None
    return {x for x in P if (x, 0) not in S}


def works(V, edges, J, Y, row):
    G = links(edges, V)
    if not safe(row, G):
        return False
    U = V-J-Y
    site = max(V)+1
    output = links(edges+[(x, site) for x in row], U | {site})
    return all(not safe(T | {site}, output) or safe(T | J, G) for T in subsets(U))


def verify_records(V, edges, J, Y, P, F, avoid, arcs, choice):
    H = links(edges, V-J-Y)
    reasons = [((x, 1), {x}) for x in F]
    reasons.extend(((x, 0), e) for x, e in zip(choice, avoid))
    records = []
    def walk(a, visited, used):
        for (x, i), reason in reasons:
            if a == (x, 1-i):
                records.append(used | reason)
        for l, b in arcs:
            if l != a or b in visited:
                continue
            tips = H[frozenset((a[0], b[0]))] if a[1] == 0 else [b[0]]
            for tip in tips:
                walk(b, visited | {b}, used | {b[0], tip})
    for source, reason in reasons:
        walk(source, {source}, reason)
    for Z in subsets(V-J-Y):
        W, pins, bad, reduced = data(V, edges, J, Y | Z)
        terminals = {(x, 1) for x in pins}
        terminals.update((x, 0) for x, e in zip(choice, avoid) if e in bad)
        possible = close(W, reduced, terminals) is not None
        assert possible == all(record & Z for record in records)
    return len(records)


def trial(rng):
    V = set(range(rng.randint(5, 9)))
    edges = []
    for e in combinations(V, 2):
        if rng.random() < .52:
            G = links(edges+[e], V)
            if not any(f <= L for L in G.values() for f in G):
                edges.append(e)
    G = links(edges, V)
    J = rng.choice([S for S in subsets(V) if 2 <= len(S) <= 4 and safe(S, G)])
    Y = {x for x in V-J if rng.random() < .14}
    P, F, avoid, arcs = data(V, edges, J, Y)
    feasible = any(works(V, edges, J, Y, R) for R in subsets(P))
    found = False
    weights = {x: rng.randint(1, 3) for x in P}
    checked = 0
    record_count = 0
    for choice in product(*avoid):
        sources = {(x, 1) for x in F} | {(x, 0) for x in choice}
        R = close(P, arcs, sources)
        if R is not None:
            assert works(V, edges, J, Y, R)
            found = True
        elif checked < 2:
            if len(P) <= 5:
                record_count += verify_records(V, edges, J, Y, P, F, avoid, arcs, choice)
            # A minimum weighted literal cut. Trim both signs in the graph.
            literals = [(x, i) for x in P for i in (0, 1)]
            best, removed = 2*sum(weights.values())+1, None
            for cut in subsets(literals):
                cost = sum(weights[x] for x, _ in cut)
                if cost < best and close(P, arcs, sources, cut) is not None:
                    best = cost
                    removed = {x for x, _ in cut}
            assert sum(weights[x] for x in removed) <= best
            W, pins, forbid, A = data(V, edges, J, Y | removed)
            assert forbid <= avoid and A <= arcs and pins <= F
            R = close(W, A, {(x, i) for x, i in sources if x in W})
            assert R is not None and works(V, edges, J, Y | removed, R)
            checked += 1
    assert feasible == found
    return int(feasible), checked, int(bool(avoid)), record_count


def shared(m):
    J = {0, 1}
    edges = [(0, 1)]
    paths = []
    for i in range(m):
        s, t, a, b = range(3+4*i, 7+4*i)
        edges.extend(product(J, (s, t)))
        edges.extend([(0, a), (0, b), (a, b), (s, a), (t, b), (2, a), (2, b)])
        paths.extend([[(s, 1), (a, 0), (b, 1), (t, 0)],
                      [(t, 1), (b, 0), (a, 1), (s, 0)]])
    V = set(range(3+4*m))
    P, F, avoid, arcs = data(V, edges, J, set())
    assert not avoid and close(P, arcs, {(x, 1) for x in F}) is None
    assert len(set().union(*map(set, paths))) == 8*m
    assert all(set(zip(path, path[1:])) <= arcs for path in paths)
    W, pins, bad, A = data(V, edges, J, {2})
    assert not bad and close(W, A, {(x, 1) for x in pins}) == F
    if m == 2:
        assert works(V, edges, J, {2}, F)


def odd_control(t, count, length):
    u, v = 0, 1
    tips = set(range(2, 2+t))
    edges = [(u, v)] + list(product((u, v), tips))
    n = 2+t
    base = set()
    for gate in (u, v):
        edges.extend([(gate, n), (n, n+1)])
        edges.extend(product([n], tips))
        base.add(n+1)
        n += 2
    D = []
    vertices = set()
    for _ in range(count):
        left = list(range(n, n+length))
        right = list(range(n+length, n+2*length))
        n += 2*length
        for gate, ring in ((u, left), (v, right)):
            edges.extend(product([gate], ring))
            D.extend(zip(ring, ring[1:]+ring[:1]))
            vertices.update(ring)
        D.extend(zip(left, right))
    edges.extend(D)
    for point in vertices:
        edges.append((point, n))
        base.add(n)
        n += 1
    for a, b in D:
        edges.extend([(a, n), (b, n)])
        base.add(n)
        n += 1
    V = set(range(n))
    J = {u, v}
    G = links(edges, V)
    assert all(not any(f <= L for f in G) for L in G.values() if L)
    assert safe(base | tips | {u}, G) and safe(base | J, G)
    assert safe(base | tips | J, links(edges[1:], V))
    P, F, avoid, arcs = data(V, edges, J, set())
    assert F == tips and not avoid
    row = close(P, arcs, {(x, 1) for x in F})
    assert row == vertices | tips
    H = links(edges, V-J)
    for a, b in D:
        assert H[frozenset((a, b))]
    sites = set(range(n, n+t))
    output = links(edges+list(product(row, sites)), (V-J) | sites)
    assert all(bool(output[e]) == bool(H[e]) for e in H)
    assert safe(base | tips, output) and safe(base | sites, output)
    assert all(not output[frozenset((s, x))] for s, x in product(sites, tips))
    assert len((V-J) | sites) == len(V)+t-2


if __name__ == "__main__":
    rng = Random(151)
    stats = tuple(map(sum, zip(*(trial(rng) for _ in range(200)))))
    print("200 trials. Feasible, literal cuts, nomination cases, path records:", stats)
    assert min(stats) > 0 and stats[0] < 200
    shared(2)
    shared(80)
    odd_control(3, 2, 5)
    odd_control(6, 4, 7)
    print("Both nonbipartite controls passed")
