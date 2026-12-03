"""Check low-mask feasibility for three supports at fourteen pure eight-spoke leaves."""

import argparse
from itertools import combinations, product
from math import prod

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver


HIGHS = tuple(range(14))
PAIRS = tuple((v, v + 1) for v in range(0, 14, 2))
PROFILES = {"3-2-2": (3, 2, 2), "3-3-1": (3, 3, 1)}


def mask(vertices):
    return sum(1 << v for v in vertices)


TRANSVERSALS = tuple(mask(picks) for picks in product(*PAIRS))
LOW_MASKS = tuple(mask(picks) for size in range(2, 6)
                  for pairs in combinations(PAIRS, size) for picks in product(*pairs))


def support_families(group_sizes):
    """Normalize endpoint labels and permute pairs within each minority group."""
    groups = tuple(group for group, size in enumerate(group_sizes) for _ in range(size))
    orientations = tuple(mask(2 * pair + int(group == minority)
                              for pair, minority in enumerate(groups))
                         for group in range(len(group_sizes)))
    for first_counts in product(*(range(size + 1) for size in group_sizes)):
        supports = []
        for pair, minority in enumerate(groups):
            other_groups = tuple(group for group in range(len(group_sizes)) if group != minority)
            offset = pair - sum(group_sizes[:minority])
            other = other_groups[int(offset >= first_counts[minority])]
            supports.extend((orientations[minority], orientations[other]))
        yield tuple(supports)


def test_family(supports, solver):
    pool = IDPool()
    distinct = set(supports)
    low = {
        m: pool.id(('mask', m))
        for m in LOW_MASKS
        if all((m & support).bit_count() <= 2 for support in distinct)
        and all(not m & (1 << v) or (m & supports[v]).bit_count() != 1 for v in HIGHS)
    }
    singleton = {v: tuple(pool.id(('singleton', v, i)) for i in range(8)) for v in HIGHS}

    def cap(variables, bound):
        variables = list(variables)
        if len(variables) > bound:
            solver.append_formula(CardEnc.atmost(variables, bound=bound, vpool=pool).clauses)

    for v in HIGHS:
        incident = [variable for m, variable in low.items() if m & (1 << v)]
        solver.append_formula(CardEnc.equals([*incident, *singleton[v]], bound=8, vpool=pool).clauses)
    cap([*low.values(), *(variable for row in singleton.values() for variable in row)], 53)

    for u, v in combinations(HIGHS, 2):
        if u ^ 1 == v:
            continue
        pair = (1 << u) | (1 << v)
        common = [(m, variable) for m, variable in low.items() if m & pair == pair]
        solver.add_clause([variable for _, variable in common])
        if (1 << v) & supports[u] or (1 << u) & supports[v]:
            cap((variable for _, variable in common), 1)
        if not (1 << v) & supports[u]:
            cap((variable for m, variable in common if not m & supports[u]), 1)
        if not (1 << u) & supports[v]:
            cap((variable for m, variable in common if not m & supports[v]), 1)

    for v in HIGHS:
        for support in TRANSVERSALS:
            if not support & (1 << v):
                missed = [variable for m, variable in low.items() if m & (1 << v) and not m & support]
                cap([*missed, *singleton[v]], 5)
    return solver.solve()


def replay(backend, profile):
    group_sizes = PROFILES[profile]
    expected = prod(size + 1 for size in group_sizes)
    expected_sat = profile == "3-3-1"
    tested = 0
    for supports in support_families(group_sizes):
        with Solver(name=backend) as solver:
            if test_family(supports, solver) != expected_sat:
                raise ValueError(f'Unexpected low-mask feasibility for {supports}')
        tested += 1
    if tested != expected:
        raise ValueError(f'Expected {expected} labeled families, found {tested}')
    outcome = "SAT" if expected_sat else "UNSAT"
    print(f'{backend} {outcome} on all {tested} support families in profile {profile}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver', choices=('cadical195', 'glucose42'))
    parser.add_argument('--profile', choices=PROFILES, default='3-2-2')
    args = parser.parse_args()
    replay(args.solver, args.profile)
