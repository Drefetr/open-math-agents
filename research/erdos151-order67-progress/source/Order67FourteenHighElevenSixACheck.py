"""High projections and discarded-low tests for six A and three lower grades."""

from collections import Counter
from json import dumps
from sys import argv

import Order67FourteenHighElevenSevenAHigh as HIGH
from Order67FourteenHighElevenEightARows import RowScreen
from Order67FourteenHighElevenSevenARows import colored_key


A = tuple(range(6))
D = tuple(range(6, 11))
A_MASK = HIGH.mask(A)


def high_check(first_d):
    initial = Counter()
    a_passed = Counter()
    t_passed = Counter()
    representatives = {}
    for shape, graph in HIGH.high_graphs(first_d, A, D):
        initial[shape] += 1
        degrees = [row.bit_count() for row in graph]
        a_options = HIGH.a_probe_options(graph, degrees, first_d, A, D)
        if not a_options:
            continue
        a_passed[shape] += 1
        t_options = {d: HIGH.t_probe_options(graph, degrees, d)
                     for d in D if degrees[d] == 3 and (graph[d] & HIGH.WM).bit_count() >= 2}
        if not all(t_options.values()):
            continue
        t_passed[shape] += 1
        representatives.setdefault(
            (shape, colored_key(graph, A_MASK, D)),
            (graph, a_options, t_options),
        )
    counts = dict(
        first_d=first_d,
        initial=initial,
        a=a_passed,
        t=t_passed,
        canonical=Counter(shape for shape, _ in representatives),
    )
    print(dumps(counts, sort_keys=True), flush=True)
    totals = (sum(initial.values()), sum(a_passed.values()), sum(t_passed.values()))
    expected = {
        3: (46837, 1150, 203),
        4: (1198, 203, 135),
    }
    canonical_counts = {
        3: {
            "C4+P1+P1": 3, "C4+P2": 1, "P3+P2+P1": 8, "P3+P3": 12,
            "P4+P1+P1": 3, "P4+P2": 5, "P5+P1": 5, "P6": 1,
        },
        4: {
            "C4+P1+P1": 16, "P2+P2+P1+P1": 2, "P3+P1+P1+P1": 3,
            "P3+P2+P1": 9, "P3+P3": 10, "P4+P1+P1": 4, "P5+P1": 10,
        },
    }
    if totals != expected[first_d] or counts["canonical"] != canonical_counts[first_d]:
        raise RuntimeError(f"Unexpected high projections for largest d={first_d}")
    return representatives


def main(solver="cadical195"):
    for first_d in (3, 4):
        unsat = Counter()
        for (shape, _), (graph, a_options, t_options) in high_check(first_d).items():
            screen = RowScreen(graph, a_options, A_MASK)
            screen.incidence_bounds()
            screen.a_probes(a_options)
            screen.t_probes(t_options)
            if screen.solve(solver) is not False:
                raise RuntimeError(f"Non-UNSAT row formula at d={first_d}, shape={shape}")
            unsat[shape] += 1
        print("UNSAT", first_d, dumps(unsat, sort_keys=True), flush=True)


if __name__ == "__main__":
    main(*argv[1:])
