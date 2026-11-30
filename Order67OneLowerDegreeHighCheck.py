"""Replay the degree-nine cycle cases with one lower-degree high.

Requires PySAT with the CaDiCaL 1.9.5 backend. The order-67 proof gives the
cycle structure and the necessary local probes through order eleven.
"""

from itertools import combinations, permutations, product

from pysat.solvers import Solver

from Order67ElevenSevenSpokeCheck import (
    HIGH_VERTICES,
    Probe,
    incidence_formula,
    independent_high_sets,
    unavoidable_excess,
)


CORE = frozenset(range(12))
LOWER_DEGREE_HIGH = 12
CYCLE_ORDERS = ((12,), (8, 4), (6, 6), (4, 4, 4))


def cycles_with_labels(orders):
    cycles = []
    start = 0
    for order in orders:
        cycles.append(tuple(range(start, start + order)))
        start += order
    return cycles


def cycle_symmetries(cycles):
    orders = tuple(map(len, cycles))
    for images in permutations(range(len(cycles))):
        if any(orders[index] != orders[image] for index, image in enumerate(images)):
            continue
        for shifts in product(*(range(order) for order in orders)):
            for signs in product((-1, 1), repeat=len(cycles)):
                mapping = {}
                for cycle, image, shift, sign in zip(cycles, images, shifts, signs):
                    for index, vertex in enumerate(cycle):
                        mapping[vertex] = cycles[image][(sign * index + shift) % len(cycle)]
                yield mapping


def high_graphs(orders, six_spoke_count):
    cycles = cycles_with_labels(orders)
    cycle_edges = {
        tuple(sorted((vertex, cycle[(index + 1) % len(cycle)])))
        for cycle in cycles
        for index, vertex in enumerate(cycle)
    }
    symmetries = tuple(cycle_symmetries(cycles))
    seen = set()
    for markings in combinations(sorted(CORE), six_spoke_count):
        if markings in seen:
            continue
        seen.update(tuple(sorted(mapping[vertex] for vertex in markings)) for mapping in symmetries)
        six_spoke = frozenset(markings)
        if any(start in six_spoke and end in six_spoke for start, end in cycle_edges):
            continue

        edges = cycle_edges | {(vertex, LOWER_DEGREE_HIGH) for vertex in six_spoke}
        neighbors = {vertex: set() for vertex in HIGH_VERTICES}
        for start, end in edges:
            neighbors[start].add(end)
            neighbors[end].add(start)
        yield six_spoke, edges, neighbors


def probe_options(edges, neighbors, bare_degrees, six_spoke):
    independent_sets = independent_high_sets(edges)
    low_deficits = {
        vertex: 7 - bare_degrees[vertex] + len(neighbors[vertex])
        for vertex in HIGH_VERTICES
    }
    result = {}
    for hub in sorted(CORE):
        options = []
        for size, supports in independent_sets.items():
            for support in supports:
                if hub in support:
                    continue
                retained = len(neighbors[hub] & support)
                if hub not in six_spoke:
                    if size != 6 or LOWER_DEGREE_HIGH in support or retained != 2:
                        continue
                    probe = Probe(11, support, 5, 74)
                elif size == 5 and retained == 3:
                    probe = Probe(10, support, 5, 63)
                elif size == 6 and retained >= 2:
                    probe = Probe(11, support, 7 - retained, 74)
                elif size == 7 and retained == 3:
                    probe = Probe(11, support, 4, 74)
                else:
                    continue

                raw = 5 * (probe.order - size) + sum(bare_degrees[high] for high in support)
                if raw - unavoidable_excess(probe, neighbors, hub) < probe.floor:
                    continue
                shortage = sum(
                    max(0, 2 - len(neighbors[high] & support))
                    for high in HIGH_VERTICES - support - {hub}
                )
                deficit = sum(low_deficits[high] for high in support)
                cap = 5 * probe.order + 26 - deficit - probe.retained_lows - shortage
                if cap >= probe.floor:
                    options.append(probe)
        result[hub] = options
    return result


def complementary_probes_required(probes, seven_spoke):
    """Test whether every choice of seven-spoke probes contains a complementary pair."""
    choices = {hub: {probe.highs for probe in probes[hub]} for hub in seven_spoke}
    all_supports = set().union(*choices.values())
    groups = {
        frozenset({support, CORE - support} & all_supports)
        for support in all_supports
    }
    # Any collection without complements extends to one support from each group.
    for supports in product(*groups):
        selected = set(supports)
        if all(options & selected for options in choices.values()):
            return False
    return True


def main():
    shape_count = 0
    cases = []
    for orders in CYCLE_ORDERS:
        for count in (3, 4):
            for six_spoke, edges, neighbors in high_graphs(orders, count):
                shape_count += 1
                seven_spoke = CORE - six_spoke
                for degree in (6, 7, 8):
                    bare_degrees = [9] * len(CORE) + [degree]
                    probes = probe_options(edges, neighbors, bare_degrees, six_spoke)
                    if not all(probes.values()):
                        continue
                    key = orders, tuple(sorted(six_spoke)), degree
                    contact_bound = 4 if complementary_probes_required(probes, seven_spoke) else 5
                    cases.append((key, edges, neighbors, bare_degrees, probes, seven_spoke, contact_bound))

    if (shape_count, len(cases), sum(case[-1] == 4 for case in cases)) != (38, 69, 57):
        raise RuntimeError("Unexpected cycle or probe counts")
    print("38 cycle shapes; 69 degree profiles passed the high-only conditions.", flush=True)

    cases.sort(key=lambda case: (sum(map(len, case[4].values())), case[0]))
    for key, edges, neighbors, bare_degrees, probes, seven_spoke, contact_bound in cases:
        formula = incidence_formula(
            edges,
            neighbors,
            probes,
            bare_degrees,
            degree_nine_core=sorted(CORE),
            exclusive_centers=sorted(seven_spoke),
            core_contact_bound=contact_bound,
        )
        with Solver(name="cadical195", bootstrap_with=formula) as solver:
            if solver.solve() is not False:
                raise RuntimeError(f"Incidence graph was not excluded: {key}")
        print("UNSAT", key, flush=True)
    print("All 69 incidence tests were UNSAT.")


if __name__ == "__main__":
    main()
