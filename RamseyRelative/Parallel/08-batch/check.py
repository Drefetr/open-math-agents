"""Finite controls for the batch proof. Python 3.10+, standard library only."""

from itertools import combinations, product

BITS = range(2)
SITES = "xyzuvwt"
EDGES = "xy yz xv zv yt uv vw wt tu".split()
CROSS = "yv yt vy vu".split()


def independent(graph, vertices):
    return all(graph[x].isdisjoint(vertices) for x in vertices)


def site_test(d):
    graph = {(i, x): set() for i in range(d) for x in SITES}
    for i in range(d):
        for j, pairs in ((i, EDGES), ((i + 1) % d, CROSS)):
            for a, b in pairs:
                graph[i, a].add((j, b))
                graph[j, b].add((i, a))
    assert all(independent(graph, row) for row in graph.values())

    # Least possible right hand side of (2) for this selection. Any
    # extra available sites can only increase the two counters.
    choices = []
    for mask in range(128):
        selected = {s for j, s in enumerate(SITES) if mask >> j & 1}
        if any(set(edge) <= selected for edge in EDGES):
            continue
        h = max(len(selected & set("xz")), int(bool(selected & set("uwt"))))
        s = int(bool(selected & set("uw")))
        choices.append((selected, 1 + h + s - len(selected)))
    assert max(len(a) for a, _ in choices) == 4
    assert [a for a, gap in choices if gap < 0] == [set("yv")]

    count = tight = 0
    for selection in product(choices, repeat=d):
        if any(a in selection[i][0] and b in selection[(i + 1) % d][0]
               for i in range(d) for a, b in CROSS):
            continue
        gap = sum(g for _, g in selection)
        assert gap >= 0
        count += 1
        tight += gap == 0
    print(f"d={d} local={len(choices)} independent tuples={count} tight={tight}")


def build(d):
    """Sections 4-5 without senders or Ramsey seeds. L=d and blocks numbered from 0."""
    blocks = range(d)
    adj, colours = {}, {}

    def edge(x, y, colour=None):
        assert x != y and frozenset((x, y)) not in colours
        colours[frozenset((x, y))] = colour
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)

    for i in blocks:
        edge(("o", i), ("p", i))
        for a, b in product(BITS, repeat=2):
            edge((a, i, b), ("o", i), a)
            edge((0, i, a), (1, i, b), 1 ^ a ^ b)

    cores = {}
    for a, i in product(BITS, blocks):
        core = cores[a, i] = set()

        def h(s, b, j):
            return ("h", a, i, s, b, j)

        for s, b, j in product(BITS, BITS, range(4)):
            x = h(s, b, j)
            core.add(x)
            for f in blocks:
                edge(x, (a, f, b), s)
            if j < 2:
                edge(x, (1-a, i, j), b ^ j)
                if b == 0:
                    edge(x, h(s, 1, j), 1-s)
            if s == 0:
                edge(x, h(1, 1-b, 1-j if j < 2 else j))
        for b, j, k in product(BITS, range(4), range(4)):
            if max(j, k) < 2:
                continue
            g = ("g", a, i, b, j, k)
            core.add(g)
            for f in blocks:
                edge(g, (a, f, 1-b))
            edge(h(0, b, j), h(1, b, k), 0)
            edge(g, h(0, b, j), 1)
            edge(g, h(1, b, k), 0)
        assert len(core) == 40

    shared = set()
    for i, j in combinations(blocks, 2):
        for a, b in product(BITS, repeat=2):
            z = ("z", i, j, a, b)
            edge(z, (0, i, a))
            edge(z, (0, j, b))
            shared.add(z)

    neutrals = [set(), set()]
    for a in BITS:
        targets = shared.union(*(cores[1-a, i] for i in blocks))
        for index in targets | set(product(blocks, BITS)) | set(blocks):
            node = ("n", a, index)
            neutrals[a].add(node)
            if index in targets:
                edge(node, index)
            for i in blocks:
                allowed = [b for b in BITS if (a, i, b) not in adj.get(index, ())]
                b = 1 if index == (i, 1) else min(allowed)
                edge(node, (a, i, b))
    for x, y in product(*neutrals):
        if x[2] != y[2]:
            edge(x, y)

    for pair, colour in colours.items():
        x, y = pair
        common = adj[x] & adj[y]
        assert bool(common) == (colour is not None)
        assert independent(adj, common)  # no K4 through this edge
    sides = [{v: {w for w in row if colours[frozenset((v, w))] in (s, None)}
              for v, row in adj.items()} for s in BITS]
    for side in sides:
        assert all(independent(side, row) for row in side.values())
    return sides, cores, shared, neutrals


def rank_function(graph):
    # Deletion / closed-neighbourhood recursion, used only on parts of size <= 42.
    from functools import cache

    @cache
    def rank(vertices):
        if not vertices:
            return 0
        v = max(vertices, key=lambda x: len(graph[x] & vertices))
        if not graph[v] & vertices:
            return len(vertices)
        rest = vertices - {v}
        return max(rank(rest), 1 + rank(rest - graph[v]))

    return lambda vertices: rank(frozenset(vertices))


def model_test(d):
    blocks = range(d)
    sides, cores, shared, neutrals = build(d)
    boundary = [{(a, i, b) for a, b in product(BITS, repeat=2)}
                | {("o", i), ("p", i)} for i in blocks]
    exterior = set(sides[0]).difference(*boundary)
    cap = len(neutrals[0]) + 33*d
    tests = witnesses = tops = 0
    for sign, graph in enumerate(sides):
        rank = rank_function(graph)
        full = [neutrals[a] | {x for i in blocks for x in cores[a, i]
                               if x[0] == "g" or x[3] == sign} for a in BITS]
        options = {}
        for a, i in product(BITS, blocks):
            union = graph[a, i, 0] | graph[a, i, 1]
            assert full[a] <= union
            for bits in product("op", repeat=d-1):
                endpoints = {(b, j) for b, j in zip(bits, sorted(set(blocks) - {i}))}
                trace = full[a] | endpoints
                assert independent(graph, trace) and len(trace) == cap-1
                assert trace - union == endpoints
                tops += 1

        for i, label in product(blocks, repeat=2):
            j = (i + 1) % d
            original = [graph[0, i, b] - boundary[i] for b in BITS]
            middle = [original[b] & cores[1, i] | {("g", 0, i, b, 2, 2)}
                      for b in BITS]
            repeated = middle[0] | shared | {("n", a, label) for a in BITS}
            local = dict(zip(SITES, (original[0], {("o", j)}, original[1],
                                     repeated, {("p", j)}, repeated, middle[1])))
            assert all(independent(graph, row) for row in local.values())
            assert all(not local[x] & local[y] for x, y in EDGES)
            assert {s for s in SITES if local[s] - exterior} == set("yv")
            rows = options[i, label] = {s: row & exterior for s, row in local.items()}
            assert not rows["y"] and not rows["v"]
            for a in BITS:
                private = cores[a, i] | {("n", a, (i, b)) for b in BITS}
                slot = {("n", a, label)}
                assert rank(private) == 34 and rank(slot) == 1
                for name in "xzuwt":
                    assert rank(private - rows[name]) <= 33
                assert rank(private - rows["x"] - rows["z"]) <= 32
                for name in "uw":
                    assert rank(slot - rows[name]) == 0
                tests += 8

        # A label or -1 (unrepaired) at every block. Check all mixed outputs.
        for labels in product(range(-1, d), repeat=d):
            chosen = {i for i in blocks if labels[i] != -1}
            used = set(labels) - {-1}
            old = set(graph).difference(*(boundary[i] for i in chosen))
            mixed = {x: graph[x] & old for x in old}
            rows = {i: options[i, labels[i]] for i in chosen}
            for i in chosen:
                for x in SITES:
                    mixed[i, x] = set()

            def join(x, y):
                mixed[x].add(y)
                mixed[y].add(x)

            for i in chosen:
                for x in SITES:
                    for p in rows[i][x]:
                        join((i, x), p)
                for x, y in EDGES:
                    join((i, x), (i, y))
                j = (i + 1) % d
                if j in chosen:
                    for x, y in CROSS:
                        join((i, x), (j, y))
                else:
                    join((i, "y"), ("o", j))
                    join((i, "v"), ("p", j))
            assert len(mixed) == len(graph) + len(chosen)
            # The old subgraph is induced and triangle-free.
            for i, x in product(chosen, SITES):
                assert independent(mixed, mixed[i, x])
            for i, j in combinations(chosen, 2):
                for x, y in product("xzuw", repeat=2):
                    assert rows[i][x] & rows[j][y] & shared

            kept = full[1] - {("n", 1, k) for k in used}
            for i in chosen:
                for b in BITS:
                    kept -= graph[0, i, b] & cores[1, i]
            kept.update(("o", i) for i in blocks if i not in chosen)
            kept.update(product(chosen, "xzuw"))
            assert independent(mixed, kept)
            assert len(kept) == cap + len(chosen) - len(used)
            witnesses += 1
    print(f"d={d} skeleton={len(sides[0])} tops={tops} "
          f"deletion tests={tests} lower witnesses={witnesses}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for size in (2, 3):
        site_test(size)
        model_test(size)
