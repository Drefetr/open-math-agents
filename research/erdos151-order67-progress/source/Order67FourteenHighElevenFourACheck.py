"""High projection and discarded-low check for four A and three lower grades."""

from collections import Counter
from itertools import combinations
from json import dumps
from sys import argv

import Order67FourteenHighElevenSevenAHigh as HIGH
from Order67FourteenHighElevenEightARows import RowScreen
from Order67FourteenHighElevenSevenARows import colored_key


A = tuple(range(4))
D = tuple(range(4, 11))
A_MASK = HIGH.mask(A)


def high_check():
    initial = Counter()
    a_passed = Counter()
    t_passed = Counter()
    representatives = {}
    for shape, graph in HIGH.high_graphs(4, A, D):
        initial[shape] += 1
        degrees = [neighbors.bit_count() for neighbors in graph]
        a_options = HIGH.a_probe_options(graph, degrees, 4, A, D)
        if not a_options:
            continue
        a_passed[shape] += 1
        t_options = {
            d: HIGH.t_probe_options(graph, degrees, d)
            for d in D
            if degrees[d] == 3 and (graph[d] & HIGH.WM).bit_count() >= 2
        }
        if not all(t_options.values()):
            continue
        t_passed[shape] += 1
        representatives.setdefault(
            (shape, colored_key(graph, A_MASK, D)),
            (graph, a_options, t_options),
        )
    counts = dict(initial=initial, a=a_passed, t=t_passed,
                  canonical=Counter(shape for shape, _ in representatives))
    print(dumps(counts, sort_keys=True), flush=True)
    totals = tuple(sum(counts[stage].values()) for stage in ("initial", "a", "t"))
    if totals != (253032, 1110, 48):
        raise RuntimeError(f"Unexpected projection totals: {totals}")
    if counts["canonical"] != {"P1+P1+P1+P1": 4, "P3+P1": 1}:
        raise RuntimeError("Unexpected colored projections")
    return representatives


def overfilled_alternative(graph, mark, support):
    pure = HIGH.mask(v for v in (*A, *D) if v in A or graph[v].bit_count() == 3)
    eligible = HIGH.mask(
        v for v in (*A, *D) if v != mark and (
            support & (1 << v) or (
                graph[v].bit_count() <= 4 and (graph[v] & support).bit_count() == 2
            )
        )
    )
    old = graph[mark]
    for additional in combinations(HIGH.vertex_ids(eligible & ~old), 4):
        alternative = old | HIGH.mask(additional)
        if any(graph[v] & alternative for v in HIGH.vertex_ids(alternative)):
            continue
        if alternative & ~support & ~pure and (alternative & ~pure).bit_count() > 1:
            continue
        omitted = HIGH.ALL ^ (alternative | (1 << mark))
        if any((graph[v] & alternative).bit_count() > 2
               for v in HIGH.vertex_ids(omitted)):
            return True
    return False


def main(solver="cadical195"):
    alternative_exclusions = Counter()
    unsat = Counter()
    for (shape, _), (graph, a_options, t_options) in high_check().items():
        viable = {
            mark: [support for support in options
                   if not overfilled_alternative(graph, mark, support)]
            for mark, options in a_options.items()
        }
        if not all(viable.values()):
            alternative_exclusions[shape] += 1
            continue
        screen = RowScreen(graph, viable, A_MASK)
        screen.incidence_bounds()
        screen.a_probes(viable)
        screen.t_probes(t_options)
        if screen.solve(solver) is not False:
            raise RuntimeError(f"Non-UNSAT row instance for {shape}")
        unsat[shape] += 1
    if alternative_exclusions != {"P1+P1+P1+P1": 4} or unsat != {"P3+P1": 1}:
        raise RuntimeError("Unexpected counts of alternative or row exclusions")
    print("alternative", dumps(alternative_exclusions, sort_keys=True), flush=True)
    print("UNSAT", dumps(unsat, sort_keys=True), flush=True)


if __name__ == "__main__":
    main(*argv[1:])
