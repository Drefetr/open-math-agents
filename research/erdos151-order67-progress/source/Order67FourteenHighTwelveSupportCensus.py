"""Census and necessary incidence tests for five through seven designated supports."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement, permutations

from pysat.solvers import Solver

from Order67FourteenHighTwelveAllLeafSupports import HIGHS, TRANSVERSALS
from Order67FourteenHighTwelveFourSupports import (
    FourSupportIncidence, deficit_capacities, every_support_used, mark_domains, screen, verify_witness,
)
from Order67TerminalScreen import vertices


EXPECTED = {
    5: {'labelled': 116280, 'overlap': 5950, 'orbits': 83, 'pairing': 10},
    6: {'orbits': 20880, 'distinct': 15182, 'overlap': 514, 'pairing': 14},
    7: {'orbits': 300122, 'distinct': 202043, 'overlap': 2396, 'pairing': 14},
}


def normalized_side(mask, row_count):
    size = mask.bit_count()
    if 2 * size > row_count or 2 * size == row_count and mask & 1:
        return ((1 << row_count) - 1) ^ mask
    return mask


def ordered_actions(types, actions):
    positions = {mask: index for index, mask in enumerate(types)}
    for action in actions:
        forward = tuple(positions[action[mask]] for mask in types)
        if all(i == j for i, j in enumerate(forward)):
            continue
        inverse = [0] * len(types)
        for i, j in enumerate(forward):
            inverse[j] = i
        before = []
        bits = 0
        for position in inverse:
            before.append(bits)
            bits |= 1 << position
        decreasing = sum(1 << i for i, j in enumerate(forward) if j < i)
        yield forward, inverse, before, decreasing


def allowed_children(prefix, actions, candidates):
    """Remove columns whose insertion makes an image lexicographically smaller."""
    for forward, inverse, before, decreasing in actions:
        transformed = tuple(sorted(forward[i] for i in prefix))
        if transformed == prefix:
            candidates &= ~decreasing
        else:
            # The transformed prefix is larger. Only an earlier mapped
            # insertion, or one tying at the first difference, can lower it.
            difference = next(i for i, (a, b) in enumerate(zip(prefix, transformed)) if a != b)
            threshold = prefix[difference]
            candidates &= ~before[threshold]
            tie = inverse[threshold]
            if candidates & (1 << tie):
                inserted = transformed[:difference] + (threshold,) + transformed[difference:]
                if inserted[:-1] < prefix or inserted[:-1] == prefix and inserted[-1] < tie:
                    candidates &= ~(1 << tie)
        if not candidates:
            break
    return candidates


def canonical_columns(types, actions):
    """Extend canonical prefixes in the sorted multiset order."""
    indexed = tuple(ordered_actions(types, actions))
    all_types = (1 << len(types)) - 1

    def walk(prefix=(), start=0):
        if len(prefix) == 7:
            yield tuple(types[i] for i in prefix)
            return
        for index in vertices(allowed_children(prefix, indexed, all_types & -(1 << start))):
            yield from walk(prefix + (index,), index)

    yield from walk()


def configurations(row_count):
    rows = tuple(range(row_count))
    types = tuple(sorted({normalized_side(mask, row_count) for mask in range(1, (1 << row_count) - 1)}))
    actions = tuple({mask: normalized_side(sum(1 << perm[row] for row in vertices(mask)), row_count)
                     for mask in types} for perm in permutations(rows))
    labelled = row_count == 5
    candidates = combinations_with_replacement(types, 7) if labelled else canonical_columns(types, actions)
    counts = Counter()
    profiles = []
    for columns in candidates:
        counts['labelled' if labelled else 'orbits'] += 1
        supports = tuple(sum(1 << (2 * i + (column >> row & 1)) for i, column in enumerate(columns))
                         for row in rows)
        if len(set(supports)) != row_count:
            continue
        if not labelled:
            counts['distinct'] += 1
        domains = mark_domains(supports)
        if not every_support_used(domains, row_count):
            continue
        counts['overlap'] += 1
        if labelled:
            if any(tuple(sorted(action[mask] for mask in columns)) < columns for action in actions):
                continue
            counts['orbits'] += 1
        screened = screen(supports, domains)
        if screened is not None:
            counts['pairing'] += 1
            profiles.append((columns, supports, screened))
    if counts != EXPECTED[row_count]:
        raise ValueError(f'Unexpected {row_count}-support census: {dict(counts)}')
    print(f'{row_count}-support census', dict(counts), flush=True)
    return profiles


def check_projection(model, active, supports):
    masks = [mask for mask, copies in model.physical_low_copies() for v in copies if v in active]
    masks.extend([0] * (53 - len(masks)))
    terminals = tuple(tuple(s for s, v in model.supports[h].items() if v in active) for h in HIGHS)
    designated = tuple(next(r for (i, r), v in model.designated.items() if i == h and v in active)
                       for h in HIGHS)
    verify_witness(masks, terminals, designated, supports=supports)
    for h in HIGHS:
        old = [mask for mask in masks if mask & (1 << h)]
        required = {s for s in TRANSVERSALS if not s & (1 << h) and sum(not s & m for m in old) == 5}
        if required != set(terminals[h]):
            raise ValueError(f'Terminal flags differ from the exact retained-low count at high {h}')
    if sum(capacity > 0 for capacity in deficit_capacities(masks, terminals)) < 6:
        raise ValueError('Fewer than six eligible deficient lows')
    print('Low masks:', tuple(masks), flush=True)
    print('Actual terminal supports:', terminals, flush=True)
    print('Designated support indices:', designated, flush=True)


def solve_profile(index, supports, screened, backend):
    with Solver(name=backend) as solver:
        model = FourSupportIncidence(supports, *screened, solver)
        model.require_all_terminals()
        model.residual_bounds()
        model.require_deficit_capacity(minimum_deficient=6)
        solver.append_formula(model.cnf)
        print(f'Case {index}: {model.variables.top} variables, {len(model.cnf)} clauses plus cardinality',
              flush=True)
        feasible = solver.solve()
        print(f'Case {index}: {backend} {"feasible incidence projection" if feasible else "UNSAT"}', flush=True)
        if feasible:
            check_projection(model, {v for v in solver.get_model() if v > 0}, supports)
        return feasible


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--supports', choices=EXPECTED, type=int, default=5)
    parser.add_argument('--solver', choices=('gluecard4', 'minicard'), default='gluecard4')
    parser.add_argument('--screen-only', action='store_true')
    parser.add_argument('--case', type=int)
    args = parser.parse_args()
    if args.case is not None and not 1 <= args.case <= EXPECTED[args.supports]['pairing']:
        parser.error(f'case must be from 1 through {EXPECTED[args.supports]["pairing"]}')
    feasible = []
    for index, (columns, supports, screened) in enumerate(configurations(args.supports), 1):
        if args.case is not None and args.case != index:
            continue
        print(f'Profile {index}: columns {columns}, masks {len(screened[1])}', flush=True)
        if not args.screen_only and solve_profile(index, supports, screened, args.solver):
            feasible.append(index)
    if not args.screen_only:
        print('Feasible profiles:', feasible, flush=True)
        if feasible:
            raise ValueError(f'Unexpected feasible profiles with {args.supports} designated supports')


if __name__ == '__main__':
    main()
