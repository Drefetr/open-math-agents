"""Necessary bare-high census for eight A, three W, and a terminal at d=3."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from json import dumps


A = tuple(range(8))
D = tuple(range(8, 11))
W = tuple(range(11, 14))
CHOSEN_A = A[:3]
OMITTED_A = A[3:]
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


def add_edges(neighbors, new_edges):
    result = list(neighbors)
    for first, second in new_edges:
        if result[first] & (1 << second) or result[first] & result[second]:
            return None
        result[first] |= 1 << second
        result[second] |= 1 << first
    return result


def a_probe_options(neighbors, high_degrees):
    options = defaultdict(list)
    for d in (1, 2, 3):
        for chosen_d in combinations(D, d):
            deficit = sum(high_degrees[vertex] - 2 for vertex in chosen_d)
            if deficit > 4:
                continue
            selected_d_mask = mask(chosen_d)
            forbidden_a = 0
            for vertex in chosen_d:
                forbidden_a |= neighbors[vertex]
            eligible = tuple(vertex_ids(AM & ~forbidden_a))
            for chosen_a in combinations(eligible, 6 - d):
                selected_a_mask = mask(chosen_a)
                if any(neighbors[vertex] & selected_a_mask for vertex in chosen_a):
                    continue
                support = selected_d_mask | selected_a_mask
                omitted = ALL ^ support
                if any((neighbors[vertex] & support).bit_count() > 2
                       for vertex in vertex_ids(omitted)):
                    continue
                for mark in vertex_ids(AM & omitted):
                    if neighbors[mark] & support == neighbors[mark]:
                        options[mark].append(support)
    return dict(options) if len(options) == len(A) else {}


def t_probe_options(neighbors, high_degrees, mark):
    old_highs = neighbors[mark]
    available = ALL ^ (old_highs | (1 << mark))
    for vertex in vertex_ids(old_highs):
        available &= ~neighbors[vertex]
    options = []
    for newcomers in combinations(vertex_ids(available), 4):
        new = mask(newcomers)
        if any(neighbors[vertex] & new for vertex in newcomers):
            continue
        support = old_highs | new
        omitted = ALL ^ (support | (1 << mark))
        crosses = [(neighbors[vertex] & support).bit_count()
                   for vertex in vertex_ids(omitted)]
        raw = 83 - (support & WM).bit_count()
        excess = 5 + sum(max(0, crossing - 2) for crossing in crosses)
        if raw - excess < 74:
            continue
        deficit = sum(high_degrees[vertex] - (1 if vertex in W else 2)
                      for vertex in vertex_ids(support))
        shortage = sum(max(0, 2 - crossing) for crossing in crosses)
        if 79 - deficit - shortage >= 74:
            options.append(support)
    return options


def w_matrices():
    pairs = tuple(combinations(D, 2))
    matrices = defaultdict(list)
    for singleton in D:
        for remaining in combinations_with_replacement(pairs, 2):
            rows = ((singleton,), *remaining)
            columns = tuple(sum(vertex in row for row in rows) for vertex in D)
            edges = [(vertex, w) for row, w in zip(rows, W) for vertex in row]
            matrices[(3, columns)].append(edges)
    for rows in combinations_with_replacement(pairs, 3):
        columns = tuple(sum(vertex in row for row in rows) for vertex in D)
        edges = [(vertex, w) for row, w in zip(rows, W) for vertex in row]
        matrices[(4, columns)].append(edges)
    return matrices


def component_shape(neighbors):
    unvisited = AM
    paths, cycles = [], []
    while unvisited:
        seed = unvisited & -unvisited
        pending = seed
        component = 0
        while pending:
            vertex = next(vertex_ids(pending))
            bit = 1 << vertex
            component |= bit
            pending = (pending | (neighbors[vertex] & AM)) & ~component
        vertices = tuple(vertex_ids(component))
        is_cycle = all((neighbors[vertex] & component).bit_count() == 2
                       for vertex in vertices)
        (cycles if is_cycle else paths).append(len(vertices))
        unvisited ^= component
    path_label = "+".join("P" + str(order) for order in sorted(paths, reverse=True))
    cycle_label = "+".join("C" + str(order) for order in sorted(cycles, reverse=True))
    return "+".join(part for part in (cycle_label, path_label) if part)


def high_graphs():
    matrices = w_matrices()
    choices = tuple(combinations(OMITTED_A, 2))
    for groups in product(choices, repeat=len(CHOSEN_A)):
        edges = [(chosen, omitted)
                 for chosen, group in zip(CHOSEN_A, groups)
                 for omitted in group]
        a_graph = add_edges([0] * 14, edges)
        if any(a_graph[vertex].bit_count() > 2 for vertex in OMITTED_A):
            continue
        shape = component_shape(a_graph)
        options = [tuple(combinations(D, 2 - a_graph[vertex].bit_count()))
                   for vertex in OMITTED_A]
        for parents in product(*options):
            core = add_edges(
                a_graph,
                [(vertex, parent)
                 for vertex, group in zip(OMITTED_A, parents)
                 for parent in group],
            )
            if core is None:
                continue
            for h in ((3, 3, 3), (4, 3, 3), (3, 4, 3), (3, 3, 4)):
                deficit = sum(h) - 6
                columns = tuple(target - core[vertex].bit_count()
                                for vertex, target in zip(D, h))
                for lower in matrices.get((deficit, columns), ()):
                    graph = add_edges(core, lower)
                    if graph is not None:
                        yield shape, graph


def replay():
    counts = defaultdict(Counter)
    survivors = []
    for shape, graph in high_graphs():
        counts["initial"][shape] += 1
        degrees = [neighbors.bit_count() for neighbors in graph]
        aprobes = a_probe_options(graph, degrees)
        if not aprobes:
            continue
        counts["a"][shape] += 1
        tprobes = {
            d: t_probe_options(graph, degrees, d)
            for d in D
            if degrees[d] == 3 and (graph[d] & WM).bit_count() >= 2
        }
        if not all(tprobes.values()):
            continue
        counts["t"][shape] += 1
        survivors.append(dict(shape=shape, graph=graph, aprobes=aprobes, tprobes=tprobes))
    expected_initial = {
        "P7+P1": 45360,
        "P5+P3": 62100,
        "C4+P3+P1": 11340,
        "C6+P1+P1": 2700,
    }
    expected_survivors = {
        "P7+P1": 19440,
        "P5+P3": 10260,
        "C4+P3+P1": 4860,
        "C6+P1+P1": 2700,
    }
    if counts["initial"] != expected_initial:
        raise RuntimeError("Unexpected initial high projections")
    if counts["a"] != expected_survivors or counts["t"] != expected_survivors:
        raise RuntimeError("Unexpected high-only survivors")
    print(dumps(counts, sort_keys=True), flush=True)
    return survivors


if __name__ == "__main__":
    replay()
