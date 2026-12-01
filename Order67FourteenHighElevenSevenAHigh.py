"""Necessary high projections for seven A and three lower-degree highs."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from json import dumps


A = tuple(range(7))
D = tuple(range(7, 11))
W = tuple(range(11, 14))
ALL = (1 << 14) - 1


def mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def vertex_ids(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


AM, DM, WM = mask(A), mask(D), mask(W)


def add_edges(neighbors, edges):
    result = list(neighbors)
    for x, y in edges:
        if result[x] & (1 << y) or result[x] & result[y]:
            return None
        result[x] |= 1 << y
        result[y] |= 1 << x
    return result


def subsets(vertices, size):
    if 0 <= size <= len(vertices):
        return tuple(combinations(vertices, size))
    return ()


def a_probe_options(graph, degrees, max_d):
    result = defaultdict(list)
    for d in range(1, max_d + 1):
        for selected_d in combinations(D, d):
            deficit = sum(degrees[v] - 2 for v in selected_d)
            if deficit > 4:
                continue
            d_mask = mask(selected_d)
            if any(graph[v] & d_mask for v in selected_d):
                continue
            forbidden = 0
            for v in selected_d:
                forbidden |= graph[v]
            eligible = tuple(vertex_ids(AM & ~forbidden))
            for selected_a in combinations(eligible, 6 - d):
                a_mask = mask(selected_a)
                if any(graph[v] & a_mask for v in selected_a):
                    continue
                support = a_mask | d_mask
                omitted = ALL ^ support
                if any((graph[v] & support).bit_count() > 2 for v in vertex_ids(omitted)):
                    continue
                for mark in vertex_ids(omitted & AM):
                    if graph[mark] & support == graph[mark]:
                        result[mark].append(support)
    return dict(result) if len(result) == len(A) else {}


def t_probe_options(graph, degrees, mark):
    old = graph[mark]
    eligible = ALL ^ (old | (1 << mark))
    for v in vertex_ids(old):
        eligible &= ~graph[v]
    result = []
    for entrants in combinations(vertex_ids(eligible), 4):
        new = mask(entrants)
        if any(graph[v] & new for v in entrants):
            continue
        support = old | new
        omitted = ALL ^ (support | (1 << mark))
        crossings = [(graph[v] & support).bit_count() for v in vertex_ids(omitted)]
        raw = 83 - (support & WM).bit_count()
        excess = 5 + sum(max(0, crossing - 2) for crossing in crossings)
        if raw - excess < 74:
            continue
        deficit = sum(degrees[v] - (1 if v in W else 2) for v in vertex_ids(support))
        shortage = sum(max(0, 2 - crossing) for crossing in crossings)
        if 79 - deficit - shortage >= 74:
            result.append(support)
    return result


def w_matrices(chosen_d, short_w):
    pairs = tuple(combinations(chosen_d, 2))
    prefixes = tuple((d,) for d in chosen_d) if short_w else ((),)
    second_rows = 2 if short_w else 3
    result = defaultdict(list)
    for prefix in prefixes:
        for rows in combinations_with_replacement(pairs, second_rows):
            full = ((prefix,) if short_w else ()) + rows
            columns = tuple(sum(d in row for row in full) for d in chosen_d)
            edges = [(d, w) for row, w in zip(full, W) for d in row]
            result[columns].append(edges)
    return result


def component_shape(graph):
    remaining = AM
    paths, cycles = [], []
    while remaining:
        pending = remaining & -remaining
        component = 0
        while pending:
            v = next(vertex_ids(pending))
            component |= 1 << v
            pending = (pending | (graph[v] & AM)) & ~component
        size = component.bit_count()
        if all((graph[v] & component).bit_count() == 2 for v in vertex_ids(component)):
            cycles.append(size)
        else:
            paths.append(size)
        remaining ^= component
    cycle_label = "+".join(f"C{n}" for n in sorted(cycles, reverse=True))
    path_label = "+".join(f"P{n}" for n in sorted(paths, reverse=True))
    return "+".join(label for label in (cycle_label, path_label) if label)


def cut_label(graph, selected, omitted):
    return tuple(
        mask(index for index, w in enumerate(omitted) if graph[v] & (1 << w))
        for v in selected
    )


def high_graphs(first_d):
    selected_a, others_a = A[:6 - first_d], A[6 - first_d:]
    selected_a_mask = mask(selected_a)
    selected_d, others_d = D[:first_d], D[first_d:]
    short_highs = (None, *others_a, *others_d, W[0]) if first_d == 3 else (None,)
    matrices = {short_w: w_matrices(selected_d, short_w) for short_w in (False, True)}
    slots = tuple(product(selected_a, others_a))
    for edge_options in range(1 << len(slots)):
        edges = [edge for index, edge in enumerate(slots) if edge_options & (1 << index)]
        a_graph = add_edges([0] * 14, edges)
        if any(a_graph[v].bit_count() > 2 for v in A):
            continue
        if any(2 - a_graph[v].bit_count() > len(others_d) for v in selected_a):
            continue
        label = cut_label(a_graph, selected_a, others_a)
        if any(tuple(sorted(cut_label(a_graph, selected_a, order))) < label
               for order in permutations(others_a)):
            continue
        shape = component_shape(a_graph)
        for short in short_highs:
            targets = [(3,) * first_d]
            if first_d == 3 and short is None:
                targets = [(4, 3, 3), (3, 4, 3), (3, 3, 4)]
            parent_choices = []
            for a in A:
                degree = 2 - a_graph[a].bit_count()
                if a in selected_a:
                    options = subsets(others_d, degree)
                elif a == short:
                    options = tuple(group + other
                                    for group in subsets(selected_d, degree - 1)
                                    for other in subsets(others_d, 1))
                else:
                    options = subsets(selected_d, degree)
                parent_choices.append(options)
            for parents in product(*parent_choices):
                ad = add_edges(a_graph, [(a, d) for a in A for d in parents[a]])
                if ad is None:
                    continue
                cross_choices = [
                    subsets(selected_d,
                            2 - (v == short) - (ad[v] & selected_a_mask).bit_count())
                    for v in others_d
                ]
                for crossings in product(*cross_choices):
                    dd = add_edges(ad, [(v, d) for v, row in zip(others_d, crossings) for d in row])
                    if dd is None:
                        continue
                    for h in targets:
                        signature = tuple((dd[v], goal) for v, goal in zip(selected_d, h))
                        if signature != tuple(sorted(signature)):
                            continue
                        columns = tuple(goal - dd[v].bit_count()
                                        for v, goal in zip(selected_d, h))
                        for entries in matrices[short in W].get(columns, ()):
                            partial = add_edges(dd, entries)
                            if partial is None:
                                continue
                            if not others_d:
                                yield shape, partial
                                continue
                            omitted_d = others_d[0]
                            possible = tuple(w for w in W if not partial[omitted_d] & partial[w])
                            min_count = max(0, 3 - partial[omitted_d].bit_count())
                            for n in range(min_count, len(possible) + 1):
                                for extras in combinations(possible, n):
                                    graph = add_edges(partial, [(omitted_d, w) for w in extras])
                                    if graph is not None:
                                        yield shape, graph


def replay():
    survivors = []
    expected = {
        3: (1640, 274, 105),
        4: (174, 69, 69),
    }
    for first_d in (3, 4):
        counts = defaultdict(Counter)
        for shape, graph in high_graphs(first_d):
            counts["initial"][shape] += 1
            degrees = [row.bit_count() for row in graph]
            aprobes = a_probe_options(graph, degrees, first_d)
            if not aprobes:
                continue
            counts["a"][shape] += 1
            tprobes = {v: t_probe_options(graph, degrees, v)
                       for v in D if degrees[v] == 3 and (graph[v] & WM).bit_count() >= 2}
            if not all(tprobes.values()):
                continue
            counts["t"][shape] += 1
            survivors.append(dict(
                first_d=first_d, shape=shape, graph=graph,
                aprobes=aprobes, tprobes=tprobes,
            ))
        print(dumps(dict(first_d=first_d, **counts), sort_keys=True), flush=True)
        totals = tuple(sum(counts[stage].values()) for stage in ("initial", "a", "t"))
        if totals != expected[first_d]:
            raise RuntimeError(f"Unexpected projection counts at d={first_d}: {totals}")
    return survivors


if __name__ == "__main__":
    replay()
