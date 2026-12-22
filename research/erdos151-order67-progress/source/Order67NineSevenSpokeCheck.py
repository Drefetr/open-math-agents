"""Replay the bare incidence exclusion for nine (9,7) and four (9,6)."""

from itertools import combinations, combinations_with_replacement, permutations

from pysat.solvers import Solver

from Order67ElevenSevenSpokeCheck import (
    HIGH_VERTICES,
    Probe,
    cycle_partitions,
    incidence_formula,
    independent_high_sets,
    unavoidable_excess,
)


CORE_DEGREES = (3, 3, 3, 3)
CORE_PAIRS = tuple(combinations_with_replacement(range(4), 2))
PAIR_INDEX = {pair: index for index, pair in enumerate(CORE_PAIRS)}
TYPE_T = frozenset(range(4))
CORE_PERMUTATIONS = tuple(permutations(range(4)))


def core_multiplicities(pair_index=0, degrees=CORE_DEGREES, multiplicities=()):
    """Enumerate all multigraphs with the four specified core degrees."""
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


def path_length_profiles(multiplicities, pair_index=0, free_vertices=9, profile=()):
    """Subdivide each core edge and use leftover vertices in separate cycles."""
    if pair_index == len(CORE_PAIRS):
        for extra_cycles in cycle_partitions(free_vertices):
            yield profile, extra_cycles
        return

    first, second = CORE_PAIRS[pair_index]
    count = multiplicities[pair_index]
    minimum_length = 4 if first == second else 1
    candidates = range(minimum_length, free_vertices + 2)
    for lengths in combinations_with_replacement(candidates, count):
        if lengths.count(1) > 1:
            continue
        interior_count = sum(length - 1 for length in lengths)
        if interior_count > free_vertices:
            continue
        yield from path_length_profiles(
            multiplicities,
            pair_index + 1,
            free_vertices - interior_count,
            (*profile, lengths),
        )


def canonical_core_profile(profile):
    return all(
        profile <= tuple(
            profile[PAIR_INDEX[tuple(sorted((permutation[first], permutation[second])))]]
            for first, second in CORE_PAIRS
        )
        for permutation in CORE_PERMUTATIONS
    )

def expand_high_graph(profile, extra_cycles):
    next_vertex = 4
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
    neighbors = {vertex: set() for vertex in HIGH_VERTICES}
    for first, second in edges:
        neighbors[first].add(second)
        neighbors[second].add(first)
    return edges, neighbors


def high_shapes():
    for multiplicities in core_multiplicities():
        for profile, extra_cycles in path_length_profiles(multiplicities):
            # Identify the profiles under every core relabeling.
            if not canonical_core_profile(profile):
                continue
            edges, neighbors = expand_high_graph(profile, extra_cycles)
            if any(neighbors[first] & neighbors[second] for first, second in edges):
                continue
            assert [len(neighbors[v]) for v in range(13)] == [3] * 4 + [2] * 9
            yield (profile, extra_cycles), edges, neighbors


def seven_spoke_options(edges, neighbors):
    a_vertices = HIGH_VERTICES - TYPE_T
    probes = {vertex: [] for vertex in a_vertices}
    supports = independent_high_sets(edges)
    for support in supports[6]:
        if len(support & TYPE_T) > 2:
            continue
        omitted = HIGH_VERTICES - support
        if any(len(neighbors[vertex] & support) > 2 for vertex in omitted):
            continue
        for vertex in omitted & a_vertices:
            if neighbors[vertex] <= support:
                probes[vertex].append(Probe(11, support, 5, 74))
    return probes, supports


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
    return [
        probe
        for probe in candidates
        if 5 * probe.order
        + 4 * len(probe.highs)
        - unavoidable_excess(probe, neighbors, hub)
        >= probe.floor
    ]


def main():
    total = 0
    a_survivors = 0
    survivors = []
    for shape, edges, neighbors in high_shapes():
        total += 1
        probes, supports = seven_spoke_options(edges, neighbors)
        if not all(probes.values()):
            continue
        a_survivors += 1
        for hub in TYPE_T:
            probes[hub] = six_spoke_options(neighbors, supports, hub)
        if all(probes.values()):
            survivors.append((shape, edges, neighbors, probes))

    assert total == 350, total
    assert a_survivors == 18, a_survivors
    assert len(survivors) == 18, len(survivors)
    print("350 high shapes; 18 pass both types of high support.", flush=True)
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
    assert excluded == 18
    print("18 incidence tests UNSAT.")


if __name__ == "__main__":
    main()
