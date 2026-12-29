"""Reproducible finite controls. Core construction and rank recursion adapted
from 08-batch/check.py at dd0059c3ada9317763f59f975de792e24661c448.
"""
from itertools import combinations, product

from cover import (choices, clauses, cover, independent, independent_sets,
                   project, solve, subsets, triangle_free)

BITS = range(2)
SITES = "xyzuvwt"
EIGHT = "xy yz zv yt uv vw wt tu".split()
NINE = EIGHT + ["xv"]
BASE = "yv yt vy vu".split()
Q = set("xzuw")


def graph(vertices, edges):
    g = {x: set() for x in vertices}
    for x, y in edges:
        g[x].add(y)
        g[y].add(x)
    return g


def blocks_graph(d, edges, cross):
    pairs = [((i, a), (i, b)) for i in range(d) for a, b in edges]
    return graph(product(range(d), SITES), pairs + list(cross))


def small():
    # Independent brute force over actual glued graphs, including triangles.
    total = feasible = candidates = 0
    for bits in product(BITS, repeat=3):
        ext, left, right = [graph("ab", ["ab"] if b else []) for b in bits]
        rows = [dict(zip("ab", t)) for t in product(independent_sets(ext), repeat=2)
                if not left["a"] or not t[0] & t[1]]
        others = [dict(zip("ab", t)) for t in product(independent_sets(ext), repeat=2)
                  if not right["a"] or not t[0] & t[1]]
        for a, b in product(rows, others):
            fixed = [((i, x), (i, y)) for i, g in enumerate((ext, left, right))
                     for x in g for y in g[x]]
            fixed += [((i, x), (0, y)) for i, table in enumerate((a, b), 1)
                      for x in table for y in table[x]]
            good = []
            for extra in subsets(product("ab", repeat=2)):
                g = graph(product(range(3), "ab"),
                          fixed + [((1, x), (2, y)) for x, y in extra])
                candidates += 1
                if triangle_free(g) and not any(independent(g, s)
                                                for s in combinations(g, 5)):
                    good.append(extra)
            result = solve(ext, left, right, a, b, 4)
            assert (result in good) if good else (result is None)
            total += 1
            feasible += bool(good)
    print(f"cover inputs={total} direct graphs={candidates} feasible={feasible}")


def conflict_example():
    ext = graph("pqmn", ["pm", "pn", "qm", "qn"])
    left, right = graph("ab", []), graph("cd", ["cd"])
    rows = {"a": set(), "b": set("pq")}
    other = {"c": {"p"}, "d": {"q"}}
    conflicts = choices(left, right, rows, other)
    demands = clauses(left, right, rows, other, independent_sets(ext), 4, conflicts)
    assert set(demands) == {frozenset({("a", s)}) for s in "cd"}
    assert solve(ext, left, right, rows, other, 4) is None
    print("one common cover: required ac,ad conflict through cd")


def masks():
    for edges in (NINE, EIGHT):
        sets = independent_sets(graph(SITES, edges))
        excess, reduced = [], []
        for s in sets:
            p = max(int(bool(s & set("xzuwt"))),
                    2 * int(any(set(pair) <= s for pair in ("xz", "uw", "xw", "xt"))))
            if len(s) > 1 + p:
                assert len(s) == 2 + p
                excess.append(''.join(sorted(s)))
            if s <= set("xzw") and len(s) > p:
                assert len(s) == p + 1
                reduced.append(''.join(sorted(s)))
            # Two-port construction and the separate Y=T=empty construction.
            p = max(int(bool(s & set("zvuwt"))),
                    2 * int(any(set(pair) <= s for pair in ("zu", "zt", "vt", "uw"))))
            assert len(s) <= p + int("x" in s) + int(bool(s & set("yw")))
            local = max(p, int("x" in s), 2 * int(set("xz") <= s or "t" in s))
            assert len(s) <= 1 + local + int(s == Q)
            p = max(int(bool(s & Q)), 2 * int(set("xz") <= s or set("uw") <= s))
            assert len(s) <= 1 + p + int(s == Q) + int("v" in s and bool(s & set("yt")))
        assert set(excess) == {"uwxz", "vy"} and set(reduced) == {"wxz", "wz"}
        print(f"edges={len(edges)} masks={len(sets)} excess={sorted(excess)} "
              f"successor={sorted(reduced)}")


def build(d):
    """08 core with the auxiliary points and neutral edges of Examples.md."""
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

    # Extra markers, a common target q, and marker f with no link.
    for i in blocks:
        edge("q", (0, i, 0))
        for b in BITS:
            edge(("e", i, b), (0, i, b))
    shared.update({("e", i, b) for i in blocks for b in BITS} | {"q", "f"})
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
        if x[2] != y[2] and not (type(x[2]) is int and type(y[2]) is int):
            edge(x, y)

    for i in blocks:
        edge(("p", i), ("n", 0, "q"))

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


def derangement(d):
    return {((i, a), ((i+1) % d, b)) for i in range(d) for a, b in BASE}


def port_edges(d, shared):
    def cycle(indices):
        return {((i, "x"), (j, s)) for i, j in zip(indices, indices[1:] + indices[:1])
                for s in "yw"}

    if not shared:
        return cycle(list(range(d)))
    if d == 4:
        return {((0, "x"), (1, "w")), ((0, "w"), (1, "y")),
                ((1, "x"), (2, "w")), ((1, "x"), (3, "w")), ((3, "x"), (2, "w"))}
    return {((i, "x"), (j, "w")) for i, j in combinations(range(min(3, d)), 2)} | (
        cycle(list(range(3, d))) if d >= 5 else set())


def two_edges(d):
    return {((i, a), (j, b)) for i, j in combinations(range(d), 2)
            for a, b in ("zw", "yv", "vt", "ty")}


def cross_check(rows, extra):
    g = blocks_graph(len(rows), EIGHT, extra)
    assert triangle_free(g)
    for (i, a), (j, b) in extra:
        assert i != j and not rows[i][a] & rows[j][b]


def compressed_ports():
    # Compress masks by endpoints of cross edges and whether xzuw is used.
    scores = {}
    for s in independent_sets(graph(SITES, EIGHT)):
        p = max(int(bool(s & set("xzuvw"))),
                2 * int("t" in s or any(set(pair) <= s for pair in ("xz", "zu", "uw"))))
        key = (s & set("xyw"), s == Q)
        scores[key] = max(scores.get(key, -10), len(s)-p)
    for d in range(2, 7):
        for shared in BITS:
            extra = port_edges(d, shared)
            assert len(extra) == 2*d-3*shared
            assert triangle_free(blocks_graph(d, EIGHT, extra))
            best = -1
            for pattern in product(scores, repeat=d):
                if any(a in pattern[i][0] and b in pattern[j][0]
                       for (i, a), (j, b) in extra):
                    continue
                value = sum(scores[k] for k in pattern)
                best = max(best, value - shared * any(u for _, u in pattern))
            assert best == d
            print(f"ports d={d} shared={shared} edges={len(extra)} max charged score={best}")


def example(d):
    ids = range(d)
    sides, cores, _, neutrals = build(d)
    boundary = [{(a, i, b) for a, b in product(BITS, repeat=2)} |
                {("o", i), ("p", i)} for i in ids]
    exterior = set(sides[0]).difference(*boundary)
    cap = len(neutrals[0]) + 33*d
    tops = ranks = vectors = witnesses = 0
    pairs = list(combinations(ids, 2))
    opts = [t for t in subsets(ids) if t]
    for sign, side in enumerate(sides):
        rank = rank_function(side)
        full = [neutrals[a] | {x for i in ids for x in cores[a, i]
                               if x[0] == "g" or x[3] == sign} for a in BITS]
        for i in ids:
            assert side["p", i] == {("o", i), ("n", 0, "q")}
            assert ("n", 0, "q") in full[0]
        for a, i in product(BITS, ids):
            planted = full[a] if a else (full[a] - {("n", 0, "q")}) | {"q"}
            union = side[a, i, 0] | side[a, i, 1]
            for pattern in product("op", repeat=d-1):
                endpoints = {(b, j) for b, j in zip(pattern, sorted(set(ids) - {i}))}
                trace = planted | endpoints
                assert independent(side, trace) and len(trace) == cap-1
                assert trace - union == endpoints
                tops += 1

        def make(i, mode, arcs=(), labels=()):
            nonlocal ranks
            j = (i+1) % d
            port = mode.startswith("port")
            x, z = (1, 0) if port else (0, 1)

            def anchor(bit):
                return side[0, i, bit] - boundary[i]

            def link(bit):
                return anchor(bit) & cores[1, i]

            def guard(a, b, k):
                return ("g", a, i, b, 2, k)

            def pool(indices):
                return {("n", a, label) for a in BITS for label in indices}

            u = link(x) | {guard(0, 1, 0)}
            w = link(z) | {guard(0, 1, 1)}
            y, v, t = set(), set(), {guard(a, 0, k) for a in BITS for k in (2, 3)}
            if mode == "lists":
                y = {"f", ("o", j)} | {("e", h, b) for h in ids if h != i for b in BITS}
                v = {("p", j)}
                u |= {"f"} | pool(labels) | {("e", h, b) for h in ids for b in BITS}
                w |= {"f"} | pool(labels) | {("e", h, 0) for h in ids}
                w |= {("e", h, 1) for h in ids if (i, h) not in arcs}
                costs = ("x", "z", "u", "w", "t", "xz", "uw", "xw", "xt")
                lost = {"y": {("o", j)}, "v": {("p", j)}}
            elif port:
                u.add(("o", j))
                w.add(("p", j))
                v = {guard(a, 0, 0) for a in BITS}
                if mode == "port1":
                    w |= pool([0])
                costs = ("x", "z", "u", "w", "v", "t", "xz", "uw", "zu", "zt", "vt")
                lost = {"u": {("o", j)}, "w": {("p", j)}}
            else:
                assert mode == "empty"
                u |= pool([0])
                w |= pool([0])
                v = pool([1]) | {("p", j)}
                t = set()
                costs = ("x", "z", "u", "w", "xz", "uw")
                lost = {"v": {("p", j)}}
            local = dict(zip(SITES, (anchor(x), y, anchor(z), u, v, w, t)))
            assert all(independent(side, row) for row in local.values())
            assert all(not local[a] & local[b] for a, b in
                       (NINE if mode == "lists" else EIGHT))
            rows, dropped = project(local, exterior)
            assert {s: r for s, r in dropped.items() if r} == lost
            for a in BITS:
                private = cores[a, i] | {("n", a, (i, b)) for b in BITS}
                assert rank(private) == 34
                for name in costs:
                    remaining = private.difference(*(rows[s] for s in name))
                    assert rank(remaining) <= 34 - (2 if name == "t" else len(name))
                    ranks += 1
            return rows

        def witness(active, used):
            # Planted B trace loses exactly two anchor hits per active block.
            trace = full[1] - {("n", 1, h) for h in used}
            for i in active:
                for b in BITS:
                    trace -= side[0, i, b] & cores[1, i]
            assert independent(side, trace) and len(trace) == cap-d-2*len(active)-len(used)
            selected = {(i, s) for i in active for s in Q}
            selected |= {(i, "y") for i in ids if i not in active}
            return trace, selected

        def lower(rows, trace, selected, extra):
            nonlocal witnesses
            assert all(not rows[i][s] & trace for i, s in selected)
            assert all(a not in selected or b not in selected for a, b in extra)
            witnesses += 1

        for arcs in subsets(pairs):
            base = derangement(d)
            additional = {((i, "w"), (j, "z")) for i, j in arcs}
            extra = base | additional
            assert triangle_free(blocks_graph(d, NINE, extra))
            options = {(i, choice): make(i, "lists", arcs, choice)
                       for i in ids for choice in opts}
            possible = [s for s in subsets(ids) if not any(i in s and j in s for i, j in arcs)]
            for labels in product(opts, repeat=d):
                rows = [options[i, labels[i]] for i in ids]
                cross_check(rows, extra)
                for i, j in pairs:
                    for a, b in product("xzuwy", repeat=2):
                        disjoint = not rows[i][a] & rows[j][b]
                        assert disjoint == ((i, j) in arcs and a+b == "wz")
                for active in possible:
                    used = set().union(*(labels[i] for i in active))
                    trace, selected = witness(active, used)
                    lower(rows, trace, selected, extra)
                    assert len(trace)+len(selected) == cap+len(active)-len(used)
                if all(len(t) == 1 for t in labels):
                    deficit = max(len(s)-len(set(labels[i] for i in s)) for s in possible)
                    assert (deficit == 0) == all(labels[i] != labels[j] or (i, j) in arcs
                                                  for i, j in pairs)
                    if not arcs:
                        assert deficit == d - len(set(labels))
                vectors += 1

        for mode in ("port0", "port1", "empty"):
            rows = [make(i, mode) for i in ids]
            shared = mode != "port0"
            extra = two_edges(d) if mode == "empty" else port_edges(d, shared)
            cross_check(rows, extra)
            traces = []
            for active in subsets(ids):
                trace, selected = witness(active, {0} if shared and active else set())
                traces.append(trace)
                lower(rows, trace, selected, set())
                induced = sum(a in selected and b in selected for a, b in extra)
                assert induced >= len(trace) + len(selected) - cap
            if mode == "empty":
                trace = full[1] - {("n", 1, 1)}
                traces.append(trace)
                for i, j in pairs:
                    for a, b in product("yt", repeat=2):
                        selected = {(h, "y") for h in ids} - {(i, "y"), (j, "y")}
                        selected |= {(i, "v"), (i, a), (j, "v"), (j, b)}
                        lower(rows, trace, selected, set())
                        assert len(trace)+len(selected) == cap+1
            if d == 2:
                g = graph(SITES, EIGHT)
                conflicts = choices(g, g, *rows)
                demands = clauses(g, g, *rows, traces, cap, conflicts)
                assert cover(conflicts, demands, len(extra)-1) is None
                chosen = {(a, b) if i == 0 else (b, a) for (i, a), (j, b) in extra}
                assert all(demand & chosen for demand in demands)
                assert independent(conflicts, chosen)
                print(f"sign={sign} {mode} legal={len(conflicts)} "
                      f"minimal planted clauses={len(demands)} minimum={len(extra)}")
    print(f"d={d} host={len(sides[0])} cap={cap} tops={tops} "
          f"rank tests={ranks} list vectors={vectors} witnesses={witnesses}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small()
    conflict_example()
    masks()
    compressed_ports()
    for size in (2, 3):
        example(size)
