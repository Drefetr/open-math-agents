"""Exhaust the three necessary subprofiles for at least 22 sites with t = 4.

Run with python3 -B upper.py. No input, dependencies, SAT solver or cache.
An adjacency row is a bit mask. All group sites here have group size four.
"""
from itertools import combinations, combinations_with_replacement, permutations, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent_sets(graph):
    return [s for s in range(1 << len(graph))
            if all(graph[v] & s == 0 for v in bits(s))]


def canonical(graph):
    """Sort by degree, then minimize over all orders within equal degrees."""
    blocks = {}
    for v, row in enumerate(graph):
        blocks.setdefault(row.bit_count(), []).append(v)
    orders = [permutations(blocks[d]) for d in sorted(blocks)]

    def relabel(order):
        return tuple(sum(1 << j for j, u in enumerate(order) if graph[v] >> u & 1)
                     for v in order)
    return min(relabel(sum(p, ())) for p in product(*orders))


def extend(graph):
    """The new neighbourhood is independent and hits every independent triple."""
    sets = independent_sets(graph)
    triples = [s for s in sets if s.bit_count() == 3]
    for row in sets:
        if all(s & row for s in triples):
            old = tuple(a | (((row >> i) & 1) << len(graph))
                        for i, a in enumerate(graph))
            yield canonical(old + (row,))


def group_types(sets):
    """For each independent I in W, add every available site in this group."""
    return [r for r in combinations_with_replacement(sets, 4)
            if all(i.bit_count() + sum(not (a & i) for a in r) <= 4
                   for i in sets)]


def compatibility(sets, groups):
    """Test pairs after including ALL edges between disjoint W-rows.

    Pick I in W and k >= 2 sites of the first group. A second-group site
    is available iff its row avoids I and meets all k rows. Cache, for a
    set of available rows and a bound, all group indices exceeding it.
    The one-group check already handles k <= 1.
    """
    cache = {}

    def bad(available, bound):
        key = available, bound
        if key not in cache:
            cache[key] = sum(1 << j for j, r in enumerate(groups)
                             if sum(b in available for b in r) > bound)
        return cache[key]

    def neighbours(r):
        possible = (1 << len(groups)) - 1
        for i in sets:
            free = [a for a in r if not a & i]
            for k in range(2, len(free) + 1):
                for picked in combinations(free, k):
                    available = frozenset(b for b in sets
                                          if not b & i and all(b & a for a in picked))
                    if available:
                        possible &= ~bad(available, 5 - i.bit_count() - k)
                    if not possible:
                        return 0
        return possible

    return [neighbours(r) for r in groups]


def cliques(adj, mask, count):
    """Nondecreasing group indices. A loop permits a repeated type."""
    if count == 0:
        yield ()
        return
    while mask:
        bit = mask & -mask
        i = bit.bit_length() - 1
        for rest in cliques(adj, mask & adj[i], count - 1):
            yield (i,) + rest
        mask ^= bit


def complete(w, groups):
    """Include every possible intergroup edge, ignoring triangles off W."""
    n = len(w)
    graph = list(w) + [0] * (4 * len(groups))
    for i, r in enumerate(groups):
        for j, a in enumerate(r):
            u = n + 4 * i + j
            graph[u] = a
            for v in bits(a):
                graph[v] |= 1 << u
            for p in range(i):
                for q, b in enumerate(groups[p]):
                    if not a & b:
                        v = n + 4 * p + q
                        graph[u] |= 1 << v
                        graph[v] |= 1 << u
    return graph


def violation(graph, n):
    """Seek an independent set with size minus occupied groups above three."""
    def search(candidates, occupied, excess):
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            v = bit.bit_length() - 1
            group = 0 if v < n else 1 << ((v - n) // 4)
            score = excess + int(group == 0 or bool(occupied & group))
            if score > 3 or search(candidates & ~graph[v], occupied | group, score):
                return True
        return False
    return search((1 << len(graph)) - 1, 0, 0)


def triangle(graph):
    for u, row in enumerate(graph):
        for v in bits(row):
            common = row & graph[v]
            if common:
                return (u, v, next(bits(common)))
    return None


def reject(graph, n):
    """Given a profile-valid graph, split on a triangle. Return node count."""
    tri = triangle(graph)
    if tri is None:
        raise RuntimeError(f"unexpected feasible graph with W size {n}: {graph}")
    if min(tri) < n:
        raise RuntimeError("unexpected triangle through W")
    nodes = 1
    for u, v in combinations(tri, 2):
        sub = graph.copy()
        sub[u] ^= 1 << v
        sub[v] ^= 1 << u
        if not violation(sub, n):
            nodes += reject(sub, n)
    return nodes


def exhaust(n, graphs):
    types = tuples = valid = nodes = 0
    for w in sorted(graphs):
        sets = independent_sets(w)
        groups = group_types(sets)
        types += len(groups)
        adj = compatibility(sets, groups)
        for indices in cliques(adj, (1 << len(groups)) - 1, 10 - n):
            tuples += 1
            graph = complete(w, [groups[i] for i in indices])
            if not violation(graph, n):
                valid += 1
                nodes += reject(graph, n)
    counts = len(graphs), types, tuples, valid, nodes
    print(n, *counts, flush=True)
    expected = {6: (15, 1543, 4079, 107, 429), 7: (9, 110, 0, 0, 0), 8: (3, 2, 0, 0, 0)}
    if counts != expected[n]:
        raise RuntimeError(counts)


if __name__ == "__main__":
    print("w classes types pair_compatible_tuples profile_valid triangle_nodes")
    graphs = {()}
    for n in range(1, 9):
        graphs = {h for g in graphs for h in extend(g)}
        if n >= 6:
            exhaust(n, graphs)
    print("All three necessary subprofiles excluded.")
