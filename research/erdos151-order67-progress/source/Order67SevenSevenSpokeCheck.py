"""Replay the seven-A closure in the two residual high-graph families."""

from itertools import combinations, combinations_with_replacement, permutations

from pysat.solvers import Solver

from Order67ElevenSevenSpokeCheck import (
    HIGH_VERTICES,
    Probe,
    cycle_partitions,
    incidence_formula,
    unavoidable_excess,
)


CORE_DEGREES = (3,) * 6
CORE_PAIRS = tuple(combinations_with_replacement(range(6), 2))
PAIR_INDEX = {pair: index for index, pair in enumerate(CORE_PAIRS)}
CORE_RELABELINGS = tuple(
    tuple(
        PAIR_INDEX[tuple(sorted((permutation[first], permutation[second])))]
        for first, second in CORE_PAIRS
    )
    for permutation in permutations(range(6))
)
LOCAL_FLOORS = {9: 52, 10: 63, 11: 74}


def core_multiplicities(pair_index=0, degrees=CORE_DEGREES, multiplicities=()):
    """Generate every labelled cubic multigraph on the six core vertices."""
    if pair_index == len(CORE_PAIRS):
        if not any(degrees):
            yield multiplicities
        return
    first, second = CORE_PAIRS[pair_index]
    if first == second:
        limit = degrees[first] // 2
    else:
        limit = min(degrees[first], degrees[second])
    for count in range(limit + 1):
        remaining = list(degrees)
        remaining[first] -= count
        remaining[second] -= count
        yield from core_multiplicities(
            pair_index + 1, remaining, (*multiplicities, count)
        )


def core_representatives():
    seen = set()
    for multiplicities in core_multiplicities():
        if multiplicities in seen:
            continue
        automorphisms = []
        for relabeling in CORE_RELABELINGS:
            image = tuple(multiplicities[index] for index in relabeling)
            seen.add(image)
            if image == multiplicities:
                automorphisms.append(relabeling)
        yield multiplicities, automorphisms


def path_profiles(multiplicities, pair_index=0, free_vertices=7, profile=()):
    """Assign lengths and put unassigned vertices in separate cycles."""
    if pair_index == len(CORE_PAIRS):
        for extra_cycles in cycle_partitions(free_vertices):
            yield profile, extra_cycles
        return
    first, second = CORE_PAIRS[pair_index]
    count = multiplicities[pair_index]
    minimum_length = 4 if first == second else 1
    for lengths in combinations_with_replacement(range(minimum_length, free_vertices + 2), count):
        if lengths.count(1) > 1:
            continue
        interior_count = sum(length - 1 for length in lengths)
        if interior_count > free_vertices:
            continue
        yield from path_profiles(
            multiplicities, pair_index + 1, free_vertices - interior_count, (*profile, lengths)
        )


def graph_neighbors(edges):
    neighbors = {vertex: set() for vertex in HIGH_VERTICES}
    for first, second in edges:
        neighbors[first].add(second)
        neighbors[second].add(first)
    return neighbors


def expand_high_graph(profile, extra_cycles):
    next_vertex = 6
    edges = set()

    def add_path(start, end, length):
        nonlocal next_vertex
        interior = list(range(next_vertex, next_vertex + length - 1))
        next_vertex += length - 1
        path = [start, *interior, end]
        edges.update(tuple(sorted(edge)) for edge in zip(path, path[1:]))

    for (first, second), lengths in zip(CORE_PAIRS, profile):
        for length in lengths:
            add_path(first, second, length)
    for length in extra_cycles:
        start = next_vertex
        next_vertex += 1
        add_path(start, start, length)
    assert next_vertex == len(HIGH_VERTICES)
    return edges, graph_neighbors(edges)


def high_shapes():
    for multiplicities, automorphisms in core_representatives():
        for profile, extra_cycles in path_profiles(multiplicities):
            if any(profile > tuple(profile[index] for index in image) for image in automorphisms):
                continue
            edges, neighbors = expand_high_graph(profile, extra_cycles)
            if any(neighbors[first] & neighbors[second] for first, second in edges):
                continue
            assert [len(neighbors[vertex]) for vertex in range(13)] == [3] * 6 + [2] * 7
            yield (profile, extra_cycles), edges, neighbors, frozenset(range(6)), None

    # The degree-five star has three square components, with T counts 2,2,1.
    center = 12
    type_t = frozenset((0, 2, 4, 6, 8))
    edges = {(vertex, center) for vertex in type_t}
    for offset in (0, 4, 8):
        for vertex in range(4):
            edge = (offset + vertex, offset + (vertex + 1) % 4)
            edges.add(tuple(sorted(edge)))
    yield ("five-spoke star",), edges, graph_neighbors(edges), type_t, center


def independent_supports(neighbors):
    supports = {}
    for size in range(4, 10):
        supports[size] = []
        for vertices in combinations(sorted(HIGH_VERTICES), size):
            support = frozenset(vertices)
            if all(not (neighbors[vertex] & support) for vertex in support):
                supports[size].append(support)
    return supports


def can_afford(probe, neighbors, hub):
    return (
        5 * probe.order + 4 * len(probe.highs)
        - unavoidable_excess(probe, neighbors, hub)
        >= probe.floor
    )


def seven_spoke_options(neighbors, supports, hub):
    return [
        Probe(11, support, 5, 74)
        for support in supports[6]
        if hub not in support
        and neighbors[hub] <= support
        and all(len(neighbors[vertex] & support) <= 2 for vertex in HIGH_VERTICES - support)
    ]


def six_spoke_options(neighbors, supports, hub):
    old_high_spokes = neighbors[hub]
    candidates = []
    for support in supports[5]:
        if hub not in support and old_high_spokes <= support:
            candidates.append(Probe(10, support, 5, 63))
    for size in (6, 7):
        for support in supports[size]:
            if hub in support:
                continue
            retained_highs = len(old_high_spokes & support)
            if retained_highs == 3:
                candidates.append(Probe(11, support, 4, 74))
            elif size == 6 and retained_highs == 2:
                candidates.append(Probe(11, support, 5, 74))
    return [probe for probe in candidates if can_afford(probe, neighbors, hub)]


def four_spoke_options(neighbors, supports, hub):
    candidates = []
    for order, floor in LOCAL_FLOORS.items():
        moves = order - 9
        for size in range(5 - moves, 6 + 2 * moves):
            for support in supports.get(size, ()):
                if hub in support:
                    continue
                retained_highs = len(neighbors[hub] & support)
                if retained_highs < 5 - moves:
                    continue
                for retained_lows in range(9 - moves - retained_highs, 5):
                    if retained_lows > order - size:
                        continue
                    probe = Probe(order, support, retained_lows, floor)
                    if can_afford(probe, neighbors, hub):
                        candidates.append(probe)
    return candidates


def main():
    total = 0
    a_survivors = 0
    survivors = []
    for shape, edges, neighbors, type_t, center in high_shapes():
        total += 1
        supports = independent_supports(neighbors)
        type_a = HIGH_VERTICES - type_t - {center}
        probes = {
            hub: seven_spoke_options(neighbors, supports, hub)
            for hub in sorted(type_a)
        }
        if not all(probes.values()):
            continue
        a_survivors += 1
        for hub in sorted(type_t):
            probes[hub] = six_spoke_options(neighbors, supports, hub)
        if center is not None:
            probes[center] = four_spoke_options(neighbors, supports, center)
        if all(probes.values()):
            survivors.append((shape, edges, neighbors, probes))

    assert total == 1296, total
    assert a_survivors == 4, a_survivors
    assert len(survivors) == 4, len(survivors)
    assert any(shape == ("five-spoke star",) for shape, *_ in survivors)
    print("1295 six-T shapes and one D-star; 4 pass every high support check.", flush=True)
    excluded = 0
    for shape, edges, neighbors, probes in sorted(
        survivors, key=lambda row: sum(map(len, row[3].values()))
    ):
        formula = incidence_formula(edges, neighbors, probes, [9] * len(HIGH_VERTICES))
        with Solver(name="cadical195", bootstrap_with=formula) as solver:
            if solver.solve() is not False:
                raise RuntimeError(f"Incidence graph was not excluded: {shape}")
        excluded += 1
        print("UNSAT", shape, flush=True)
    assert excluded == 4
    print("4 incidence tests UNSAT.")


if __name__ == "__main__":
    main()
