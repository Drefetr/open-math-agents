"""Replay the 23 finite incidence exclusions for eleven A and two T highs.

The other high-only survivor is K_2,3 plus two 4-cycles, excluded by the
disjoint retained-low count in Erdos 151 Order 67 Proof.md.
Requires PySAT with the CaDiCaL 1.9.5 backend.
"""

from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


HIGH_VERTICES = frozenset(range(13))
LOW_VERTICES = range(54)
TYPE_T = frozenset((0, 1))
HAND_PROOF_SHAPE = ("theta", 2, 2, 2, (4, 4))


@dataclass(frozen=True)
class Probe:
    order: int
    highs: frozenset[int]
    retained_lows: int
    floor: int


def cycle_partitions(vertex_count, min_cycle=4):
    """Partitions into cycle orders at least four, in nondecreasing order."""
    if vertex_count == 0:
        yield ()
    for length in range(min_cycle, vertex_count + 1):
        for rest in cycle_partitions(vertex_count - length, length):
            yield (length, *rest)


def make_high_graph(shape):
    kind, first, second, third, extra_cycles = shape
    next_vertex = 2
    edges = set()

    def add_path(start, end, length):
        nonlocal next_vertex
        interior = list(range(next_vertex, next_vertex + length - 1))
        next_vertex += length - 1
        path = [start, *interior, end]
        edges.update(tuple(sorted(edge)) for edge in zip(path, path[1:]))

    if kind == "theta":
        for length in (first, second, third):
            add_path(0, 1, length)
    else:
        add_path(0, 0, first)
        add_path(1, 1, second)
        add_path(0, 1, third)

    for length in extra_cycles:
        start = next_vertex
        next_vertex += 1
        add_path(start, start, length)

    assert next_vertex == len(HIGH_VERTICES)
    return edges


def high_shapes():
    # The two degree-three vertices are in a theta or a joined-cycle component.
    for first, second, third in combinations_with_replacement(range(1, 14), 3):
        if second == 1 or first + second < 4:
            continue
        for extras in cycle_partitions(14 - first - second - third):
            yield "theta", first, second, third, extras

    for first, second in combinations_with_replacement(range(4, 13), 2):
        for bridge in range(1, 15 - first - second):
            for extras in cycle_partitions(14 - first - second - bridge):
                yield "barbell", first, second, bridge, extras


def high_neighbors(edges):
    neighbors = {vertex: set() for vertex in HIGH_VERTICES}
    for start, end in edges:
        neighbors[start].add(end)
        neighbors[end].add(start)
    return neighbors


def independent_high_sets(edges):
    supports_by_size = {}
    for size in range(5, 8):
        supports = []
        for vertices in combinations(sorted(HIGH_VERTICES), size):
            support = frozenset(vertices)
            if not any({a, b} <= support for a, b in edges):
                supports.append(support)
        supports_by_size[size] = supports
    return supports_by_size


def unavoidable_excess(probe, neighbors, marked_hub):
    return sum(
        max(
            0,
            len(neighbors[vertex] & probe.highs)
            + (probe.retained_lows if vertex == marked_hub else 0)
            - 2,
        )
        for vertex in HIGH_VERTICES - probe.highs
    )


def probe_options(edges, neighbors):
    independent_sets = independent_high_sets(edges)
    probes = {}
    for hub in sorted(HIGH_VERTICES):
        old_high_spokes = neighbors[hub]
        candidates = []
        if hub not in TYPE_T:
            for support in independent_sets[6]:
                if hub in support or not old_high_spokes <= support:
                    continue
                if all(
                    len(neighbors[vertex] & support) <= 2
                    for vertex in HIGH_VERTICES - support - {hub}
                ):
                    candidates.append(Probe(11, support, 5, 74))
        else:
            for support in independent_sets[5]:
                if hub not in support and old_high_spokes <= support:
                    candidates.append(Probe(10, support, 5, 63))
            for size in (6, 7):
                for support in independent_sets[size]:
                    if hub in support:
                        continue
                    retained_highs = len(old_high_spokes & support)
                    if retained_highs == 3:
                        candidates.append(Probe(11, support, 4, 74))
                    elif size == 6 and retained_highs == 2:
                        candidates.append(Probe(11, support, 5, 74))
        probes[hub] = candidates

    return {
        hub: [
            probe
            for probe in candidates
            if 5 * probe.order
            + 4 * len(probe.highs)
            - unavoidable_excess(probe, neighbors, hub)
            >= probe.floor
        ]
        for hub, candidates in probes.items()
    }


def incidence_formula(
    edges,
    neighbors,
    probes,
    bare_degrees,
    *,
    degree_nine_core=(),
    exclusive_centers=(),
    core_contact_bound=5,
):
    """Encode the necessary bare-incidence conditions for the given probes."""
    formula = CNF()
    pool = IDPool()

    def variable(*name):
        return pool.id(name)

    def bare_contact(low, high):
        return variable("bare", low, high)

    def add(clause, condition=None):
        formula.append(clause if condition is None else [-condition, *clause])

    def at_most(literals, bound, condition=None):
        if bound < 0:
            add([], condition)
        elif bound < len(literals):
            for clause in CardEnc.atmost(
                literals, bound, vpool=pool, encoding=1
            ).clauses:
                add(clause, condition)

    def exactly(literals, count, condition=None):
        at_most(literals, count, condition)
        at_most([-literal for literal in literals], len(literals) - count, condition)

    def conjunction(result, left, right):
        formula.extend([[-result, left], [-result, right], [result, -left, -right]])

    for low in LOW_VERTICES:
        at_most([bare_contact(low, high) for high in HIGH_VERTICES], 5)
        at_most(
            [bare_contact(low, high) for high in degree_nine_core],
            core_contact_bound,
        )
        for start, end in edges:
            add([-bare_contact(low, start), -bare_contact(low, end)])
    for high in HIGH_VERTICES:
        exactly(
            [bare_contact(low, high) for low in LOW_VERTICES],
            bare_degrees[high] - len(neighbors[high]),
        )

    for center in exclusive_centers:
        exclusive_lows = []
        for low in LOW_VERTICES:
            exclusive = variable("exclusive among degree nine", center, low)
            exclusive_lows.append(exclusive)
            contact = bare_contact(low, center)
            other_contacts = [
                bare_contact(low, high) for high in degree_nine_core if high != center
            ]
            add([-exclusive, contact])
            for other in other_contacts:
                add([-exclusive, -other])
            add([-contact, *other_contacts, exclusive])
        at_most([-low for low in exclusive_lows], len(LOW_VERTICES) - 5)

    # Sort the low vertices lexicographically by their incidence vectors.
    for low in range(len(LOW_VERTICES) - 1):
        previous_equal = None
        for high in sorted(HIGH_VERTICES):
            left = bare_contact(low, high)
            right = bare_contact(low + 1, high)
            add([-left, right], previous_equal)

            equal_prefix = variable("equal prefix", low, high)
            add([left, right, equal_prefix], previous_equal)
            add([-left, -right, equal_prefix], previous_equal)
            add([-equal_prefix, -left, right])
            add([-equal_prefix, left, -right])
            if previous_equal is not None:
                add([-equal_prefix, previous_equal])
            previous_equal = equal_prefix

    for hub, options in probes.items():
        selectors = []
        low_anchors = [variable("low anchor", hub, low) for low in LOW_VERTICES]
        for option_index, probe in enumerate(options):
            selected = variable("probe support", hub, option_index)
            selectors.append(selected)
            exactly(low_anchors, probe.order - len(probe.highs), selected)

            for low in LOW_VERTICES:
                for high in probe.highs:
                    add([-low_anchors[low], -bare_contact(low, high)], selected)

            low_crossings = {}
            for high in sorted(HIGH_VERTICES - probe.highs):
                contacts = []
                for low in LOW_VERTICES:
                    crossing = variable("low crossing", hub, high, low)
                    conjunction(crossing, low_anchors[low], bare_contact(low, high))
                    contacts.append(crossing)
                low_crossings[high] = contacts
            exactly(low_crossings[hub], probe.retained_lows, selected)

            slack = (
                5 * probe.order
                + sum(bare_degrees[high] - 5 for high in probe.highs)
                - probe.floor
                - unavoidable_excess(probe, neighbors, hub)
            )
            additional_excess = []

            def count_excess(name, contacts, free_contacts):
                at_most(contacts, free_contacts + slack, selected)
                for unit in range(1, slack + 1):
                    threshold = free_contacts + unit
                    if threshold > len(contacts):
                        break
                    penalty = variable("excess", hub, option_index, name, unit)
                    additional_excess.append(penalty)
                    for clause in CardEnc.atmost(
                        contacts, threshold - 1, vpool=pool, encoding=1
                    ).clauses:
                        add([penalty, *clause], selected)

            for high, contacts in low_crossings.items():
                if high != hub:
                    free = max(0, 2 - len(neighbors[high] & probe.highs))
                    count_excess(("high", high), contacts, free)
            for low in LOW_VERTICES:
                count_excess(
                    ("low", low),
                    [bare_contact(low, high) for high in sorted(probe.highs)],
                    2,
                )
            at_most(additional_excess, slack, selected)

        add(selectors)
        at_most(selectors, 1)

    return formula


def main():
    shapes = list(high_shapes())
    assert len(shapes) == 47
    survivors = []
    for shape in shapes:
        edges = make_high_graph(shape)
        neighbors = high_neighbors(edges)
        probes = probe_options(edges, neighbors)
        if all(probes.values()):
            survivors.append((shape, edges, neighbors, probes))
    assert len(survivors) == 24
    assert any(shape == HAND_PROOF_SHAPE for shape, *_ in survivors)
    print("47 high shapes; 24 survived the high-only conditions.", flush=True)

    checked = 0
    for shape, edges, neighbors, probes in sorted(
        survivors, key=lambda row: sum(map(len, row[3].values()))
    ):
        if shape == HAND_PROOF_SHAPE:
            continue
        formula = incidence_formula(edges, neighbors, probes, [9] * len(HIGH_VERTICES))
        with Solver(name="cadical195", bootstrap_with=formula) as solver:
            if solver.solve() is not False:
                raise RuntimeError(f"Incidence graph was not excluded: {shape}")
        checked += 1
        print("UNSAT", shape, flush=True)
    assert checked == 23
    print("23 incidence tests UNSAT; one shape handled by the hand proof.")


if __name__ == "__main__":
    main()
