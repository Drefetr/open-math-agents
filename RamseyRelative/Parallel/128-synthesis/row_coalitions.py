"""Joint protection records vs direct site installation. No Ramsey tables."""
from itertools import combinations, product
from random import Random

from neutral_rows import cliques
from repeated_opening import links, safe, rank
from two_tables import subsets


def direct(G, edges, U, groups, rows):
    sites = list(range(-len(groups), 0))
    extra = [(v, z) for z, row in zip(sites, rows) for v in row]
    out = links(edges + extra, U | set(sites))
    return all(not safe(S | {z}, out) or safe(S | group, G)
               for z, group in zip(sites, groups) for S in subsets(U))


def records(P, F, E, H, avoid, B):
    reasons = [((x, 1), {x}) for x in F]
    bad = [c for c in avoid | B if c <= P]
    arcs = {}
    for e in H:
        if e <= P:
            for a in e:
                b, = e - {a}
                arcs.setdefault((a, 1), []).append((b, 0))
                if e in E-B:
                    arcs.setdefault((a, 0), []).append((b, 1))

    def walk(v, seen, used, terminals):
        for (a, sign), reason in terminals:
            if v == (a, 1-sign):
                yield used | reason
        for u in arcs.get(v, []):
            if u not in seen:
                yield from walk(u, seen | {u}, used | {u[0]}, terminals)

    for choice in product(*bad):
        src = reasons + [((x, 0), c) for x, c in zip(choice, bad)]
        yield [rec for v, why in src for rec in walk(v, {v}, why, src)]


def compare(V, edges, groups):
    G = links(edges, V)
    U = V-set.union(*groups)
    H = links(edges, U)
    K = cliques(G)
    data = []
    for J in groups:
        P = {x for e in G if e & J for x in U & e}
        traces = [c & U for c in K if c <= U | J and c & J and c & U]
        F = {x for c in traces if len(c) == 1 for x in c}
        E = {c for c in traces if len(c) == 2}
        data.append((P, F, E))
    payments = subsets(U)
    passed = set()
    for B in subsets(set().union(*(d[2] for d in data))):
        tips = [e | {v} for e in B for v in H[e]]
        for lists in product(*(records(*d, H, K, B) for d in data)):
            union = tips + sum(lists, [])
            passed.update(frozenset(Y) for Y in payments if all(Y & r for r in union))
    for Y in payments:
        options = [[R for R in subsets(P-Y) if safe(R, G)] for P, _, _ in data]
        feasible = any(direct(G, edges, U-Y, groups, rows) for rows in product(*options))
        assert feasible == (frozenset(Y) in passed)
    return len(payments)


def family(m, t):
    edges, leaves, aux = [], set(), set()
    V = set()

    def add(*adj):
        v = len(V)
        V.add(v)
        edges.extend((a, v) for a in adj)
        return v

    groups, tips, rows, private = [], [], [], []
    gates = []
    for i in range(m):
        u = add()
        v = add(u)
        gates.append(u)
        groups.append({u, v})
        T = {add(u, v) for _ in range(t)}
        tips.append(T)
        rows.append(set(T))
        aux.add(add(v, *T))
        for s in T:
            a = add(u, s)
            b = add(u, a)
            c = add(u, b)
            d = add(u, c, s)
            private.extend([a, b, c, d])
    aux.update(private)
    q = m*(t-2)-1
    Y = {add(*private) for _ in range(q)}
    aux.update(Y)
    for i, j in combinations(range(m), 2):
        for _ in range(m+2):
            p = add(gates[i])
            r = add(gates[j], p)
            aux.update([p, r])
            rows[i].add(p)
            rows[j].add(r)
    leaf = {a: add(a) for a in aux}
    leaves.update(leaf.values())
    G = links(edges, V)
    assert all(not any(e <= L for e in G) for L in G.values())
    C = len(leaves)+m*(t+1)
    maxima = []
    for A in subsets(range(m)):
        S = leaves.copy()
        for i in range(m):
            S.update(groups[i] if i in A else tips[i] | {gates[i]})
        assert safe(S, G) and C-len(S) == len(A)*(t-1)
        if not A:
            for pair in groups:
                erased = links([e for e in edges if set(e) != pair], V)
                assert safe(S | pair, erased)
    for choices in product(*groups):
        maxima.append(leaves.union(*tips, choices))
    assert all(any(safe(S-{z} | {a}, G) for S in maxima) for a, z in leaf.items())
    U = V-Y-set.union(*groups)
    extra = []
    for R in rows:
        assert not any(e <= R for e in G)
        for _ in range(t):
            z = add()
            U.add(z)
            extra.extend((z, v) for v in R)
    out = links(edges+extra, U)
    assert all(not L for L in out.values())
    assert len(U) == C+len(leaves)+m+1
    assert safe(leaves.union(*tips), out)
    assert (m-1)*(t-1) < q and q+m+2 > m*(t-1)


if __name__ == "__main__":
    rng = Random(151)
    count = 0
    for _ in range(180):
        V = set(range(7))
        groups = [{0, 1}, {2}]
        edges = [e for e in combinations(V, 2)
                 if e not in [(0, 2), (1, 2)] and rng.random() < .43]
        G = links(edges, V)
        if safe(groups[0], G) and not any(e <= L for e in G for L in G.values()):
            count += compare(V, edges, groups)
    print("joint deletion checks", count)
    U = set(range(2, 8))
    edges = [(2, 3), (4, 5), (6, 7)] + list(product([0, 1], U))
    G = links(edges, U | {0, 1})
    assert rank(G, U | {0, 1}) == 6
    assert direct(G, edges, U, [{0}], [set()])
    assert direct(G, edges, U, [{1}], [U])
    assert not direct(G, edges, U, [{0}, {1}], [set(), U])
    for m in (2, 3, 4):
        family(m, m+3)
    print("resurrection and full-family controls passed")
