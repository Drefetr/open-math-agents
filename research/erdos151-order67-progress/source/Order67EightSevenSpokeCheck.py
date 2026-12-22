"""Replay the eight-A star case through local probes of order at most eleven."""

from itertools import combinations

from pysat.solvers import Solver

from Order67ElevenSevenSpokeCheck import (
    HIGH_VERTICES,
    Probe,
    incidence_formula,
    unavoidable_excess,
)
from Order67OneLowerDegreeHighCheck import (
    CYCLE_ORDERS,
    LOWER_DEGREE_HIGH as STAR_CENTER,
    high_graphs,
)


LOCAL_FLOORS = {9: 52, 10: 63, 11: 74}


def independent_supports(neighbors):
    supports = {}
    for size in range(4, 9):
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


def five_spoke_options(neighbors, supports):
    candidates = []
    for order, floor in LOCAL_FLOORS.items():
        moves = order - 9
        for size in range(4 - moves, 5 + 2 * moves):
            for support in supports.get(size, ()):
                if STAR_CENTER in support:
                    continue
                retained_highs = len(neighbors[STAR_CENTER] & support)
                if retained_highs < 4 - moves:
                    continue
                for retained_lows in range(9 - moves - retained_highs, 6):
                    if retained_lows > order - size:
                        continue
                    probe = Probe(order, support, retained_lows, floor)
                    if can_afford(probe, neighbors, STAR_CENTER):
                        candidates.append(probe)
    return candidates


def main():
    total = 0
    a_survivors = 0
    survivors = []
    for orders in CYCLE_ORDERS:
        for type_t, edges, neighbors in high_graphs(orders, 4):
            total += 1
            profile = orders, tuple(sorted(type_t))
            supports = independent_supports(neighbors)
            type_a = HIGH_VERTICES - type_t - {STAR_CENTER}
            probes = {
                hub: seven_spoke_options(neighbors, supports, hub)
                for hub in sorted(type_a)
            }
            if not all(probes.values()):
                continue
            a_survivors += 1
            for hub in sorted(type_t):
                probes[hub] = six_spoke_options(neighbors, supports, hub)
            probes[STAR_CENTER] = five_spoke_options(neighbors, supports)
            if all(probes.values()):
                survivors.append((profile, edges, neighbors, probes))

    assert total == 20, total
    assert a_survivors == 10, a_survivors
    assert len(survivors) == 10, len(survivors)
    print("20 star shapes; 10 pass every high support check.", flush=True)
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
    assert excluded == 10
    print("10 incidence tests UNSAT.")


if __name__ == "__main__":
    main()
