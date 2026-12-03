"""Eleven eight-spoke highs at independence twelve and maximum bare degree nine."""

import argparse
from itertools import permutations

from pysat.solvers import Solver

from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighTwelveEightSpokeIncidence import incidence_formula
from Order67TerminalScreen import vertices


EXPECTED = (
    (((0, 0, 0), (2, 2, 3), 2, 0, (7, 7, 6)), (3414865, 7713076, 1336, 1400)),
    (((0, 4, 2), (2, 1, 2), 3, 0, (7, 7, 6)), (3311460, 7493731, 1144, 1383)),
    (((4, 4, 3), (1, 1, 1), 4, 0, (7, 7, 6)), (3943928, 8909649, 1112, 1367)),
    (((0, 0, 0), (2, 2, 2), 2, 1, (7, 7, 7)), (6888713, 14955940, 782, 1524)),
)


def projections():
    for isolated in (0, 1):
        leaves = 11 - isolated
        for pairs in range(leaves // 2 + 1):
            for attached in compositions(leaves - 2 * pairs, 3):
                if not all(0 < d <= leaves - pairs - 6 for d in attached):
                    continue
                for graph in triangle_free_atlas(3):
                    automorphisms = (
                        p for p in permutations(range(3))
                        if all(sum(1 << p[u] for u in vertices(graph[v])) == graph[p[v]] for v in range(3))
                    )
                    if any(tuple(attached[i] for i in p) < attached for p in automorphisms):
                        continue
                    degrees = tuple(d + row.bit_count() for d, row in zip(attached, graph, strict=True))
                    if all(2 <= h <= 3 - isolated for h in degrees):
                        yield graph, attached, pairs, isolated, tuple(9 - h for h in degrees)


def replay(backend, case):
    candidates = tuple(projections())
    remaining = tuple(
        record for record in candidates if overlap_search(record, independence=12, coverage=True)[0]
    )
    if len(candidates) != 7 or remaining != tuple(record for record, _ in EXPECTED):
        raise ValueError(f"Unexpected twelve-terminal projections: {len(candidates)}, {remaining}")
    print("high projections:", len(candidates), "after coverage:", len(remaining), flush=True)
    for i, (record, expected_size) in enumerate(EXPECTED, 1):
        if case is not None and case != i:
            continue
        clauses, variables, choices, masks = incidence_formula(record)
        size = variables, len(clauses), choices, masks
        if size != expected_size:
            raise ValueError(f"Unexpected formula for graph {i}: {size}")
        print(f"graph {i}, variables, clauses, choices, masks:", *size, flush=True)
        with Solver(name=backend, bootstrap_with=clauses) as solver:
            clauses.clear()
            if solver.solve():
                raise ValueError(f"{backend} found a surviving incidence formula for graph {i}")
        print(f"graph {i}: {backend} UNSAT", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", nargs="?", choices=("cadical195", "glucose42"), default="glucose42")
    parser.add_argument("--case", type=int, choices=range(1, 5))
    args = parser.parse_args()
    replay(args.solver, args.case)
