"""Finite regression tests for Matching and Sink. Python standard library only."""
from itertools import combinations, permutations, product


def heawood():
    # Points are 1..7, lines 8..14, adjacency is a binary dot product.
    points = set(range(1, 8))
    lines = set(range(8, 15))
    graph = {v: set() for v in points | lines}
    for u, v in product(points, lines):
        if (u & (v - 7)).bit_count() % 2 == 0:
            graph[u].add(v)
            graph[v].add(u)
    assert all(len(nb) == 3 for nb in graph.values())
    cycles = set()
    for triple in combinations(points, 3):
        other = {next(iter(graph[u] & graph[v])) for u, v in combinations(triple, 2)}
        if len(other) == 3:
            c = frozenset(triple) | other
            assert all(len(graph[u] & c) == 2 for u in c)
            # Direct complementary matchings, independent of the displayed one.
            assert any(all(v in graph[u] for u, v in zip(sorted(points - c), perm))
                       for perm in permutations(lines - c))
            cycles.add(c)
    assert len(cycles) == 28
    assert any(c.isdisjoint(d) for c, d in combinations(cycles, 2))
    for b in graph:
        avoid = [c for c in cycles if not (c & ({b} | graph[b]))]
        assert len(avoid) == 4
        for u in graph:
            for v in graph[u]:
                assert any(c.isdisjoint({u, v}) for c in avoid)
    print("Heawood: 28 central hexagons, 4 per closed-neighbourhood avoidance test")


def trees():
    # Enumerate labelled trees as connected sets of n-1 edges.
    for n in range(4, 7):
        vertices = range(n)
        count = best = 0
        for edges in combinations(combinations(vertices, 2), n - 1):
            adj = [set() for _ in vertices]
            for a, b in edges:
                adj[a].add(b)
                adj[b].add(a)
            dist = {}
            for root in vertices:
                todo = [root]
                dist[root, root] = 0
                for u in todo:
                    for v in adj[u]:
                        if (root, v) not in dist:
                            dist[root, v] = dist[root, u] + 1
                            todo.append(v)
            if len(dist) != n * n:
                continue
            count += 1
            paths = sum(dist[i, j] == 3 for i, j in combinations(vertices, 2))
            assert paths == sum((len(adj[i])-1) * (len(adj[j])-1) for i, j in edges)
            # Four possible terminal pairs on the unique five-step path.
            best = max(best, paths + 4 * (max(dist.values()) == 5))
        assert count == n ** (n - 2)
        assert best == {4: 1, 5: 2, 6: 7}[n]
        print(f"{n-1} tree edges: {count} labelled trees, singleton bound {best}")


def rim():
    # The nonrim positions other than the special one are unrestricted.
    for d, r in [(6, 5), (7, 5), (8, 5), (7, 4), (8, 4)]:
        positions = set(range(d))
        least = d
        for rim_ports in combinations(positions, r):
            for special in positions - set(rim_ports) if r == 4 else [None]:
                bad = 0
                for u in positions:
                    v = (u+1) % d
                    if (u in rim_ports and v in rim_ports) or (
                        special in (u, v) and (u in rim_ports or v in rim_ports)
                    ):
                        bad += 1
                least = min(least, bad)
        assert least >= 2
        print(f"degree {d}, rim {r}: at least {least} forbidden singleton corners")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks execute")
    heawood()
    trees()
    rim()
