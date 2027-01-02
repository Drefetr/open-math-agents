"""Check paths, physical rows and the alternative two-vertex opening."""
from itertools import combinations, product
from random import Random

from collective_prices import index_test
from repeated_opening import links, safe


def check_row(edges, V, J, paid, row):
    U = V-J-paid
    G, H = links(edges, V), links(edges, U)
    assert row <= U and not any(e <= row for e in H)
    for e, tips in G.items():
        if not e & J or e & paid:
            continue
        if not tips:
            assert (e-J) & row
        for w in tips-paid:
            trace = (e | {w})-J
            assert trace & row or (trace in H and not H[trace])
    return H


def relay(rng):
    # Private links on both sides with independently supplied alternate tips.
    u, v = 0, 1
    T = set(range(2, 5))
    L, R = {5, 6, 9, 10}, {7, 8, 11, 12}
    sides = [{5, 6, 7, 8}, {9, 10, 11, 12}]
    E = [(u, v)]+list(product((u, v), T))
    for i, P in enumerate(sides):
        E.extend(product([i], P))
    P = L | R
    private = [(l, r) for A in sides for l, r in product(A & L, A & R)
               if rng.random() < .7]
    E.extend(private)
    for w in T:
        for x in rng.sample(sorted(P), len(P)):
            if rng.random() < .45 and not any((w, y) in E and
                    ((x, y) in private or (y, x) in private) for y in P):
                E.append((w, x))
    n = 13
    for l, r in private:
        if rng.random() < .75:
            E.extend([(l, n), (r, n)])
            n += 1
    V = set(range(n))
    G = links(E, V)
    assert all(not any(frozenset(e) in G for e in combinations(tips, 2))
               for tips in G.values())
    S = set(rng.sample(sorted(T), rng.randint(1, len(T))))
    H = links(E, V-{u, v}-(T-S))
    # Use negative integers for minus copies.
    arcs = [(w, l) for w, l in product(S, L) if (w, l) in E]
    arcs += [(r, -w) for w, r in product(S, R) if (w, r) in E]
    arcs += [(r, l) for l, r in private]
    arcs += [(l, r) for l, r in private if H[frozenset((l, r))]]
    sinks = {-w for w in S}

    def reach(cut):
        seen = S-cut
        while True:
            more = {y for x, y in arcs if x in seen}-cut-seen
            if not more:
                return seen
            seen |= more

    vertices = P | S | sinks
    for size in range(len(S)+1):
        cuts = [set(A) for A in combinations(vertices, size) if not reach(set(A)) & sinks]
        if cuts:
            break
    for cut in cuts:
        removed = {abs(x) for x in cut}
        assert len(removed) <= size
        seen = reach(removed | {-x for x in removed})
        row = (S | (L-seen) | (R & seen))-removed
        row |= {x for x in P-removed if any(not G[e] for e in G if x in e and e & {u, v})}
        check_row(E, V, {u, v}, (T-S) | removed, row)
    return size, len(cuts)


def repair(k, graph, b, helpers):
    a = 2*k+2
    p = (b+1)*k*a
    V, edges = set(), []

    def group(n=1):
        g = set(range(len(V), len(V)+n))
        V.update(g)
        return g

    def join(A, B):
        edges.extend(product(A, B))

    u, v = sorted(group(k)), sorted(group(k))
    x, y = group(), group()
    join(x, y)
    public, options, leaves, extra = [], [], set(), set()
    for i in range(k):
        edges.append((u[i], v[i]))
        public.append(group(a))
        join(public[i], x | y | {u[i], v[i]})
        options.append([group(a) for _ in range(b)])
        for block in options[i]:
            join(block, x | {u[i]})
            L0 = group(a)
            leaves |= L0
            edges.extend(zip(sorted(L0), sorted(block)))
        if helpers:
            for gate in (u[i], v[i]):
                L0 = group()
                extra |= L0
                join(group(), public[i] | L0 | {gate})
    for i, j in graph:
        edges.append((u[i], u[j]))
        for t in range(b):
            join(options[i][t], options[j][t])
    left, right = group(p), group(p)
    edges.extend(zip(sorted(left), sorted(right)))
    join({min(leaves)}, left)
    C = 2*p+k+1+len(extra)
    i = 0
    J = {u[i], v[i]}
    neighbours = {u[j] for j in range(k) if (i, j) in graph or (j, i) in graph}
    row = set.union(public[i], neighbours, *options[i])
    H = check_row(edges, V, J, set(), row)
    witness = (set.union(*public) | leaves | extra | right | y | set(v))-J
    assert safe(witness, H) and len(witness) == C-1
    n = len(V)
    sites = group(a)
    join(sites, row)
    output = links(edges, V-J)
    assert len(V-J) == n+a-2 and safe(witness, output)
    assert all(not tips for e, tips in output.items() if e & sites)
    assert all(output[e] == H[e] for e in H)
    # Exact upper via the independent group caps in the proof.
    without_sites = max(p+k*a+k-1+1, p+2*(k-1)+2)+len(extra)
    with_sites = max(p+(k-1)*(a+1)+1, p+2*(k-1)+2)+len(extra)+a
    assert len(leaves)+max(with_sites, without_sites) == C-1


if __name__ == "__main__":
    rng = Random(151)
    rows = [relay(rng) for _ in range(160)]
    assert max(s for s, _ in rows) >= 2
    print("160 link systems and", sum(count for _, count in rows), "minimum cuts passed")
    k, E, b, _ = index_test()
    for flag in (True, False):
        repair(k, E, b, flag)
    print("Both paired repairs checked, including equality witnesses")
