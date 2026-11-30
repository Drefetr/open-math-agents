"""Enumerate five-A bare high graphs with a terminal selecting four T."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from json import dumps


A = tuple(range(5))
D = tuple(range(5, 10))
W = tuple(range(10, 14))
CHOSEN_A, OMITTED_A = A[:2], A[2:]
CHOSEN_D, OMITTED_D = D[:4], D[4]
ALL = (1 << 14) - 1


def mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def vertex_ids(bitset):
    while bitset:
        bit = bitset & -bitset
        yield bit.bit_length() - 1
        bitset ^= bit


AM = mask(A)
DM = mask(D)
WM = mask(W)
CHOSEN_A_MASK = mask(CHOSEN_A)


def add_edges(neighbors, edges):
    result = list(neighbors)
    for first, second in edges:
        if result[first] & (1 << second) or result[first] & result[second]:
            return None
        result[first] |= 1 << second
        result[second] |= 1 << first
    return result


def subsets(vertices, size):
    if 0 <= size <= len(vertices):
        return tuple(combinations(vertices, size))
    return ()


def a_supports(neighbors, high_degrees):
    result = defaultdict(list)
    for d in (3, 4):
        for selected_d in combinations(D, d):
            deficit = sum(high_degrees[vertex] - 2 for vertex in selected_d)
            if deficit > 4:
                continue
            selected_d_mask = mask(selected_d)
            if any(neighbors[vertex] & selected_d_mask for vertex in selected_d):
                continue
            avoid = 0
            for vertex in selected_d:
                avoid |= neighbors[vertex]
            possible_a = tuple(vertex_ids(AM & ~avoid))
            for selected_a in combinations(possible_a, 6 - d):
                a_mask = mask(selected_a)
                if any(neighbors[vertex] & a_mask for vertex in selected_a):
                    continue
                support = a_mask | selected_d_mask
                if any((neighbors[vertex] & support).bit_count() > 2
                       for vertex in vertex_ids(ALL ^ support)):
                    continue
                for mark in vertex_ids(AM ^ a_mask):
                    if neighbors[mark] & support == neighbors[mark]:
                        result[mark].append(support)
    return dict(result) if len(result) == len(A) else {}


def t_supports(neighbors, high_degrees, hub):
    old_highs = neighbors[hub]
    available = ALL ^ (old_highs | (1 << hub))
    for vertex in vertex_ids(old_highs):
        available &= ~neighbors[vertex]
    result = []
    for newcomers in combinations(vertex_ids(available), 4):
        newcomer_mask = mask(newcomers)
        if any(neighbors[vertex] & newcomer_mask for vertex in newcomers):
            continue
        support = old_highs | newcomer_mask
        others = ALL ^ (support | (1 << hub))
        crosses = [(neighbors[vertex] & support).bit_count()
                   for vertex in vertex_ids(others)]
        raw = 83 - (support & WM).bit_count()
        excess = 5 + sum(max(0, crossing - 2) for crossing in crosses)
        if raw - excess < 74:
            continue
        deficit = sum(high_degrees[vertex] - (1 if vertex in W else 2)
                      for vertex in vertex_ids(support))
        shortage = sum(max(0, 2 - crossing) for crossing in crosses)
        if 79 - deficit - shortage >= 74:
            result.append(support)
    return result


def w_matrices():
    pair_rows = tuple(combinations(CHOSEN_D, 2))
    matrices = defaultdict(list)
    for rows in combinations_with_replacement(pair_rows, 4):
        column_counts = Counter(vertex for row in rows for vertex in row)
        columns = tuple(column_counts[vertex] for vertex in CHOSEN_D)
        edges = tuple((vertex, w) for row, w in zip(rows, W) for vertex in row)
        matrices[columns].append(edges)
    return matrices


def high_graphs():
    matrices = w_matrices()
    a_crossings = tuple(product(CHOSEN_A, OMITTED_A))
    for bits in range(1 << len(a_crossings)):
        edges_a = [edge for index, edge in enumerate(a_crossings) if bits & (1 << index)]
        a_neighbors = add_edges([0] * 14, edges_a)
        if any(a_neighbors[a].bit_count() > 2 for a in A):
            continue
        choices = [
            subsets((OMITTED_D,) if a in CHOSEN_A else CHOSEN_D,
                    2 - a_neighbors[a].bit_count())
            for a in A
        ]
        for parents in product(*choices):
            ad = add_edges(a_neighbors, [(a, d) for a in A for d in parents[a]])
            if ad is None:
                continue
            already = (ad[OMITTED_D] & CHOSEN_A_MASK).bit_count()
            for group in subsets(CHOSEN_D, 2 - already):
                dd = add_edges(ad, [(OMITTED_D, d) for d in group])
                if dd is None:
                    continue
                columns = tuple(3 - dd[d].bit_count() for d in CHOSEN_D)
                for lower_edges in matrices.get(columns, ()):
                    partial = add_edges(dd, lower_edges)
                    if partial is None:
                        continue
                    pool = tuple(w for w in W if not partial[OMITTED_D] & partial[w])
                    min_size = max(0, 3 - partial[OMITTED_D].bit_count())
                    for size in range(min_size, len(pool) + 1):
                        for extras in combinations(pool, size):
                            graph = add_edges(partial, [(OMITTED_D, w) for w in extras])
                            if graph is not None:
                                yield len(edges_a), graph


def connected(vertices, neighbors):
    seen = 0
    pending = vertices & -vertices
    while pending:
        vertex = next(vertex_ids(pending))
        bit = 1 << vertex
        seen |= bit
        pending = (pending | (vertices & neighbors[vertex])) & ~seen
    return seen == vertices


def verify_survivor(a_edges, graph, aprobes):
    assert all(graph[d].bit_count() == 3 for d in D)
    a_degrees = sorted((graph[a] & AM).bit_count() for a in A)
    if a_edges == 4:
        assert a_degrees == [0, 2, 2, 2, 2]
        assert all((support & DM).bit_count() == 4
                   for probes in aprobes.values() for support in probes)
        return "four-cycle and isolate"

    assert a_edges == 2
    universal = [d for d in D if graph[d] & WM == graph[d]]
    assert len(universal) == 2
    u, v = universal
    old_triple = graph[u]
    assert old_triple == graph[v]
    exceptional_w = WM ^ old_triple
    parents = set(D) - set(universal)
    for p in parents:
        assert graph[p] & WM == exceptional_w
        assert (graph[p] & AM).bit_count() == 2
    core = AM | mask(parents)
    assert all((graph[vertex] & core).bit_count() == 2 for vertex in vertex_ids(core))
    assert all(support & mask(universal) == mask(universal)
               for probes in aprobes.values() for support in probes)

    if a_degrees == [0, 1, 1, 1, 1]:
        assert connected(core, graph)
        order = []
        vertex = next(vertex_ids(core))
        remaining = core
        while remaining:
            order.append(vertex)
            remaining ^= 1 << vertex
            options = graph[vertex] & remaining
            if options:
                vertex = next(vertex_ids(options))
        distance_three = [0] * 14
        for i, vertex in enumerate(order):
            distance_three[vertex] = mask((order[(i + 3) % 8], order[(i - 3) % 8]))
        assert connected(AM, distance_three)
        return "two edges and isolate"

    assert a_degrees == [0, 0, 1, 1, 2]
    center = next(a for a in A if (graph[a] & AM).bit_count() == 2)
    endpoints = graph[center] & AM
    isolates = AM ^ (endpoints | (1 << center))
    p = next(vertex_ids(graph[next(vertex_ids(endpoints))] & DM))
    others = mask(parents - {p})
    assert all(graph[a] & DM == 1 << p for a in vertex_ids(endpoints))
    assert all(graph[a] == others for a in vertex_ids(isolates))
    universal_mask = mask(universal)
    first = universal_mask | (1 << center) | (1 << p) | isolates
    second = universal_mask | endpoints | others
    assert all(aprobes[a] == [first] for a in vertex_ids(endpoints))
    assert all(aprobes[a] == [second] for a in vertex_ids(isolates | (1 << center)))
    return "three-vertex path and two isolates"


def main():
    raw, a_ok, t_ok, shapes = Counter(), Counter(), Counter(), Counter()
    for a_edges, graph in high_graphs():
        raw[a_edges] += 1
        degrees = [row.bit_count() for row in graph]
        aprobes = a_supports(graph, degrees)
        if not aprobes:
            continue
        a_ok[a_edges] += 1
        if any(not t_supports(graph, degrees, d)
               for d in D if degrees[d] == 3 and (graph[d] & WM).bit_count() >= 2):
            continue
        t_ok[a_edges] += 1
        shapes[verify_survivor(a_edges, graph, aprobes)] += 1
    assert raw == {2: 32670, 3: 42984, 4: 3708}
    assert a_ok == {2: 846, 3: 720, 4: 972}
    assert t_ok == {2: 90, 4: 36}
    assert shapes == {
        "two edges and isolate": 72,
        "three-vertex path and two isolates": 18,
        "four-cycle and isolate": 36,
    }
    print(dumps(dict(raw=raw, a_ok=a_ok, t_ok=t_ok, shapes=shapes), sort_keys=True))


if __name__ == "__main__":
    main()
