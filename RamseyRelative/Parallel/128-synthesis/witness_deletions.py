"""Constructive regression families. No search over graphs or Ramsey numbers."""
from itertools import combinations


def edge(x, y):
    return frozenset((x, y))


def bare(e, graph, vertices):
    return e in graph and not any(all(edge(v, z) in graph for v in e) for z in vertices-e)


def fragile():
    # The old triangle abc is blocked by the template az and old bare bz.
    a, b, c, z = range(4)
    v = set(range(4))
    tri = {edge(x, y) for x, y in combinations((a, b, c), 2)}
    start = {edge(a, z), edge(b, z)}
    individual = start | (tri-{edge(a, b)})
    assert bare(edge(a, z), individual, v)
    assert not bare(edge(a, z), individual | tri, v)
    assert bare(edge(b, c), individual, v)
    assert not bare(edge(b, c), tri, v-{z})
    # After whole-conflict initialization bc is absent. After z leaves
    # the whole triangle can be restored and bc alone is still safe.
    assert edge(b, c) not in start


def bipartite(h, template, centres, targets, full):
    # Original G is complete bipartite. Every original conflict is bare.
    t = set().union(*template)
    x = set(range(max(t)+1, max(t)+1+h))
    old = {edge(i, j) for i in t for j in x}
    alive = t | x
    def saturate(graph):
        for i in sorted(t & alive, key=lambda i: (i not in centres, i)):
            for j in x & alive:
                if not any(edge(i, z) in template and edge(z, j) in graph
                           for z in t & alive):
                    graph.add(edge(i, j))
        return graph
    graph = saturate(template.copy())
    initial = graph.copy()
    history, used, charges, spokes = [], set(), set(), set()
    for labels in targets:
        w = labels | (alive & x)
        assert w <= alive
        assert all(not (e <= w) for e in graph | initial)
        margin = min(len(labels), len(x & alive))
        assert margin > 0
        for earlier, a, gap in history:
            if full:
                assert not any(e <= (earlier & w) for e in old)
            assert len(earlier-w) >= (gap if full else gap-len(a))
        records = []
        for i in sorted(labels):
            for j in sorted(x & alive):
                options = [z for z in (t & alive)-w
                           if edge(i, z) in template and edge(z, j) in graph]
                assert options
                records += [(i, j, z) for z in options]
        a, outside = set(), set()
        for i, j, z in records:
            if not ({i, j, z} & (a | outside)):
                a.update((i, j))
                outside.add(z)
        assert all({i, j, z} & (a | outside) for i, j, z in records)
        assert len(a) == 2*len(outside) > 0
        if full:
            assert not used & (a | outside)
            used.update(a | outside)
        history.append((w, a, margin))
        alive -= (a | outside) if full else outside
        graph = {e for e in graph if e <= alive}
        added = {e for e in old if e <= w-a}
        assert not added & (charges | graph)
        charged = {edge(i, z) for i, j, z in records if i not in a and j not in a}
        assert not charged & spokes
        assert all(e & outside for e in charged)
        assert min(len(charged), len(added)) >= margin-len(a)
        charges.update(added)
        spokes.update(charged)
        graph = saturate(graph | added)
        assert all(bare(e, graph, alive) for e in template if e <= alive)
    return len(used), len(charges)


def controls():
    fragile()
    for m in (1, 2, 4):
        h = 7*m
        f = {edge(i, h+i) for i in range(h)}
        centres = set(range(h))
        groups = [set(range(h+i, h+i+m)) for i in range(0, h, m)]
        bipartite(h, f, centres, groups, False)
        # The fixed excess order is h+m even as X loses m, then 2m points.
        growing = [groups[0], set.union(*groups[1:3]), set.union(*groups[3:])]
        used, _ = bipartite(h, f, centres, growing, True)
        assert used == 3*h
        # Three stars. A single centre can veto a whole batch of contacts.
        stars = {edge(i, 3+i*m+j) for i in range(3) for j in range(m)}
        leaves = [set(range(3+i*m, 3+(i+1)*m)) for i in range(3)]
        _, charged = bipartite(h, stars, {0, 1, 2}, leaves, False)
        assert charged == 3*(m-1)*(h-1)
    print("OK: fragile edge, repeated witnesses, outside-only and full deletions")


if __name__ == "__main__":
    controls()
