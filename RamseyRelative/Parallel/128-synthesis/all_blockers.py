"""Small actual-graph tests for AllBlockers."""
from itertools import combinations
from random import Random
import networkx as nx

from repeated_opening import links, safe


def options(G, x, T):
    if any(G.get(frozenset((x, v))) == set() for v in T):
        return None
    return {z for e in G if e <= T and x in G[e] for z in G[e] if z != x}


def solve(A, rows, G, K):
    requests = {(x, i): options(G, x, T) for x in A for i, T in enumerate(rows)}
    net = nx.DiGraph()
    net.add_nodes_from(['s', 't'])
    inf = len(requests)+1
    for (x, i), opts in requests.items():
        r = ('r', x, i)
        net.add_edge('s', r, capacity=1)
        if opts is None:
            net.add_edge(r, 't', capacity=inf)
            continue
        for z in opts:
            net.add_edge(r, ('p', x, z), capacity=inf)
            net.add_edge(('p', x, z), z, capacity=1)
            net.add_edge(z, 't', capacity=K)
    f, (left, _) = nx.minimum_cut(net, 's', 't')
    D = {z for z in left if isinstance(z, int)}
    Z = {x: {v[2] for v in left if isinstance(v, tuple) and v[:2] == ('p', x)
             and v[2] not in D} for x in A}
    E = {(x, i) for (x, i), opts in requests.items()
         if opts is None or opts-D-Z[x]}
    assert f == K*len(D)+sum(map(len, Z.values()))+len(E)

    def direct(todo, used):
        if not todo:
            return 0
        (x, i), *rest = todo
        opts = requests[x, i]
        if opts is None:
            return 1+direct(rest, used)
        best = direct(rest, used)
        for z in opts:
            if (x, z) not in used and sum(y == z for _, y in used) < K:
                best = max(best, 1+direct(rest, used | {(x, z)}))
        return best

    assert f == direct(list(requests), set())
    return f, D, Z, E


def run():
    rng = Random(153)
    A, V, tips = {0, 1, 2}, set(range(12)), {9, 10, 11}
    rows = [{3, 4}, {5, 6}, {7, 8}]
    for _ in range(60):
        edges = []
        for T in rows:
            edges.append(tuple(T))
            for z in {rng.choice(sorted(tips))} | A:
                for v in T:
                    if z in tips or rng.random() < .55:
                        edges.append((z, v))
        G = links(edges, V)
        assert all(safe(T, links(edges, V-A)) for T in rows)
        for k in (1, 2):
            f, D, Z, E = solve(A, rows, G, k)
            for W in (A, {0}, {1, 2}):
                Y = W | D | set().union(*(Z[x] for x in W))
                H = links(edges, V-Y)
                for i, T in enumerate(rows):
                    good = {x for x in W if (x, i) not in E}
                    for j in range(3):
                        for S in combinations(T-Y, j):
                            if safe(set(S), H):
                                assert safe(set(S) | good, G)
    # Three different rounds, one extra tip and no alternative.
    edges = [tuple(T) for T in rows]+[(z, v) for z in (0, 9) for T in rows for v in T]
    G = links(edges, V)
    assert solve({0}, rows, G, 9)[0] == 1
    assert all(options(G, 0, T) == {9} for T in rows)
    # A mixed edge is invisible on both singleton rows.
    edges = [(0, 1), (0, 2), (3, 1), (3, 2), (1, 2)]
    G = links(edges, set(range(4)))
    assert solve({0}, [{1}, {2}], G, 1)[0] == 0
    assert safe({1, 2}, links(edges, {1, 2, 3}))
    assert not safe({0, 1, 2}, G)
    print("120 flow/cut/direct comparisons, returns, reuse and mixed-pair tests passed.")


if __name__ == "__main__":
    run()
