"""High projection and discarded-low check for five A and three lower grades."""

from collections import Counter
from json import dumps
from sys import argv

import Order67FourteenHighElevenSevenAHigh as HIGH
from Order67FourteenHighElevenEightARows import RowScreen
from Order67FourteenHighElevenSevenARows import colored_key


A = tuple(range(5))
D = tuple(range(5, 11))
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
    if totals != (16443, 489, 125):
        raise RuntimeError(f"Unexpected projection totals: {totals}")
    if counts["canonical"] != {
        "C4+P1": 7,
        "P1+P1+P1+P1+P1": 2,
        "P2+P2+P1": 7,
        "P3+P1+P1": 14,
        "P3+P2": 3,
        "P4+P1": 1,
        "P5": 1,
    }:
        raise RuntimeError("Unexpected colored projections")
    return representatives


def main(solver="cadical195"):
    unsat = Counter()
    for (shape, _), (graph, a_options, t_options) in high_check().items():
        screen = RowScreen(graph, a_options, A_MASK)
        screen.incidence_bounds()
        screen.a_probes(a_options)
        screen.t_probes(t_options)
        if screen.solve(solver) is not False:
            raise RuntimeError(f"Non-UNSAT row instance for {shape}")
        unsat[shape] += 1
    print("UNSAT", dumps(unsat, sort_keys=True), flush=True)


if __name__ == "__main__":
    main(*argv[1:])
