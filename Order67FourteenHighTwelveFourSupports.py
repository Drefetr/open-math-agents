"""Classify the four-support incidence profiles on seven bare high pairs."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

from pysat.solvers import Solver

from Order67FourteenHighThirteenDegreeNineTwelveEightIncidence import Incidence
from Order67FourteenHighTwelveAllLeafPrivatePairs import MATCHING, PrivatePairIncidence, allows_overlap
from Order67FourteenHighTwelveAllLeafSupports import HIGHS, LOW_MASKS, TRANSVERSALS
from Order67TerminalScreen import vertices


ROW_ORDERS = tuple(permutations(range(4)))
COLUMN_ACTIONS = tuple(tuple(
    sum((((2 * c >> p[0]) ^ (2 * c >> p[j])) & 1) << (j - 1) for j in range(1, 4))
    for c in range(8)
) for p in ROW_ORDERS)
SURVIVING_COLUMNS = (1, 2, 3, 4, 5, 6, 7)
SPLIT_COLUMNS = (1, 1, 2, 2, 3, 5, 6)

WITNESS_SUPPORTS = (5461, 9830, 10601, 10901)
WITNESS_CHOICES = (1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 2, 1, 2, 0)
WITNESS_MASKS = (
    516, 4100, 160, 272, 2064, 8224, 8320, 2304, 4608, 37, 25, 22, 42,
    577, 385, 322, 642, 9217, 6145, 5122, 10242, 2116, 1156, 1096, 2184,
    8452, 4360, 8712, 8272, 4240, 4192, 1552, 1312, 2592,
    1, 1, 2, 2, 4, 8, 8, 16, 32, 64, 64, 128, 256, 512, 1024, 1024, 2048, 4096, 8192,
)
WITNESS_TERMINALS = (
    (9830, 6746, 9626), (5461, 10901, 10601), (10601, 9626), (5461, 10901, 9830),
    (5801, 9830), (5461, 6746), (10901, 5801, 9626), (5461, 6746),
    (5801, 9830), (10601, 9626), (10901, 10601, 6566), (5801, 9830), (10601, 9626), (5461, 6746),
)
PARITY_CHOICES = (1, 0, 2, 0, 1, 3, 3, 2, 1, 0, 2, 1, 3, 0)
PARITY_MASKS = (
    132, 520, 1028, 8200, 96, 272, 2064, 4128, 1152, 4160, 2304, 8704,
    37, 25, 22, 42, 577, 385, 322, 642, 9217, 6145, 5122, 10242, 2116,
    1096, 2184, 8452, 4612, 4360, 8272, 4240, 8352, 1552, 1312, 2592,
    1, 1, 2, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 0,
)
PARITY_TERMINALS = (
    (9830, 6746, 9626), (5461, 10901, 5801), (10601, 6746), (5461, 6566),
    (5801, 9830), (10901, 9626), (10901, 9626), (10601, 6746), (5801, 9830),
    (5461, 6566), (10601, 6746), (5801, 9830), (10901, 9626), (5461, 6566),
)


def configurations():
    for columns in combinations_with_replacement(range(1, 8), 7):
        if any(tuple(sorted(action[c] for c in columns)) < columns for action in COLUMN_ACTIONS):
            continue
        rows = (0,) + tuple(sum((c >> j & 1) << i for i, c in enumerate(columns)) for j in range(3))
        if len(set(rows)) == 4:
            yield columns, tuple(sum(1 << (2 * i + (row >> i & 1)) for i in range(7)) for row in rows)


def mark_domains(supports):
    close = tuple(tuple(T for T in supports if T != S and (T & S).bit_count() > 3) for S in supports)
    return tuple(tuple(r for r, S in enumerate(supports)
                       if not S & (1 << h) and all(not T & (1 << h) for T in close[r])) for h in HIGHS)


def every_support_used(domains, support_count):
    states = {0}
    for domain in domains:
        states = {state | 1 << r for state in states for r in domain}
    return (1 << support_count) - 1 in states


def pairings(remaining, edges):
    if not remaining:
        yield ()
        return
    first = remaining & -remaining
    for j in vertices(remaining ^ first):
        pair = first | 1 << j
        if pair in edges:
            for rest in pairings(remaining ^ pair, edges):
                yield (pair, *rest)


def screen(supports, domains):
    masks = tuple(m for m in LOW_MASKS if all((m & S).bit_count() <= 2 for S in supports))
    allowed_pairs = {(h, r): None for h, domain in enumerate(domains) for r in domain}
    while every_support_used(domains, len(supports)):
        candidates = {key: set() for key in allowed_pairs}
        available = set()
        keep = []
        for m in masks:
            incident = tuple(vertices(m))
            possible = []
            for h in incident:
                options = []
                for r in domains[h]:
                    pair = m & supports[r]
                    allowed = allowed_pairs[h, r]
                    if not pair or (pair.bit_count() == 2 and (allowed is None or pair in allowed)):
                        options.append((r, pair))
                possible.append(options)
            if not all(possible):
                continue
            keep.append(m)
            available.update(combinations(incident, 2))
            for h, rows in zip(incident, possible, strict=True):
                for r, pair in rows:
                    if pair:
                        candidates[h, r].add(pair)
        if any((i, j) not in available for i, j in combinations(HIGHS, 2) if i ^ 1 != j):
            return None
        matched = {}
        for (h, r), edges in candidates.items():
            entrants = supports[r] & ~MATCHING[h]
            used = {pair for matching in pairings(entrants, edges) for pair in matching}
            if used:
                matched[h, r] = used
        narrowed = tuple(tuple(r for r in domain if (h, r) in matched) for h, domain in enumerate(domains))
        if narrowed == domains and matched == allowed_pairs:
            return domains, tuple(keep)
        domains, allowed_pairs, masks = narrowed, matched, tuple(keep)
    return None


class NativePairIncidence(PrivatePairIncidence):
    def __init__(self, family, solver):
        self.solver = solver
        super().__init__(family)

    def at_most(self, literals, bound, guard=None):
        if bound < 0:
            self.cnf.append([] if guard is None else [-guard])
        elif len(literals) > bound:
            if guard is None:
                self.solver.add_atmost(literals, bound)
            else:
                size = len(literals)
                self.solver.add_atmost(literals + [guard] * (size - bound), size)

    def physical_low_copies(self):
        incidence = list(self.rows.items())
        incidence.extend((1 << h, [self.variables.id(('single', h, i)) for i in range(8)]) for h in HIGHS)
        return incidence

    def residual_bounds(self):
        incidence = self.physical_low_copies()
        for support, (maximum, limits) in residual_limits().items():
            contacted = [-v for m, row in incidence if m & support for v in row]
            self.at_most(contacted, len(contacted) - (53 - maximum))
            weighted_missed = [v for m, row in incidence if not m & support for v in row
                               for _ in range(m.bit_count())]
            for r, cap in limits.items():
                # All bounds here weaken as the residual size decreases.
                smaller = self.variables.id(('smaller residual', support, r))
                self.at_most(contacted, len(contacted) - (54 - r), smaller)
                self.at_most(weighted_missed, cap, -smaller)

    def require_deficit_capacity(self, *, minimum_deficient=0):
        incidence = self.physical_low_copies()
        nonempty = [v for _, copies in incidence for v in copies]
        zero_copies = [self.variables.id(('zero low copy', count))
                       for count in range(1, max(1, minimum_deficient) + 1)]
        for count, copy in enumerate(zero_copies, 1):
            self.at_most(nonempty, 53 - count, copy)
        self.cnf.extend([-later, earlier] for earlier, later in zip(zero_copies, zero_copies[1:]))
        capacity = list(zero_copies) if minimum_deficient else zero_copies * 3
        for mask, copies in incidence:
            weight = 5 - mask.bit_count()
            if not weight:
                continue
            eligible = self.variables.id(('unretained', mask))
            for mark in vertices(mask):
                for support, option in self.supports[mark].items():
                    if not mask & support:
                        self.cnf.append([-eligible, -option])
            for v in copies:
                chosen = self.variables.id(('deficit copy', v))
                self.cnf.extend(([-chosen, v], [-chosen, eligible]))
                capacity.extend([chosen] * (1 if minimum_deficient else weight))
        self.at_most([-v for v in capacity], len(capacity) - (minimum_deficient or 3))


class FourSupportIncidence(NativePairIncidence):
    def __init__(self, supports, domains, masks, solver):
        self.solver = solver
        self.family = (None,) * 14
        self.allowed_masks = masks
        Incidence.__init__(self, MATCHING, HIGHS, maximum=0)
        used = [[] for _ in supports]
        self.designated = {}
        for h, domain in enumerate(domains):
            choices = []
            for r in domain:
                option = self.supports[h].get(supports[r])
                if option is not None:
                    picked = self.variables.id(('designated', h, r))
                    self.designated[h, r] = picked
                    self.cnf.append([-picked, option])
                    choices.append(picked)
                    used[r].append(picked)
            self.cnf.append(choices)
            self.at_most(choices, 1)
        self.cnf.extend(used)


def residual_limits():
    limits = {}
    for S in TRANSVERSALS:
        limits[S] = 21, {18: 78, 19: 61, 20: 44, 21: 27}
        for h in vertices(S):
            limits[S ^ (1 << h)] = 26, {22: 96, 23: 80, 24: 64, 25: 40, 26: 20}
    return limits


def verify_witness(masks, terminals, designated, *, supports=WITNESS_SUPPORTS):
    if len(masks) != 53 or any(not 0 <= m < 1 << 14 or
                               (m not in LOW_MASKS and m.bit_count() > 1) for m in masks):
        raise ValueError('Invalid physical low masks')
    if any(n > 1 and m.bit_count() > 1 for m, n in Counter(masks).items()):
        raise ValueError('A nonsingleton mask is repeated')
    incident = tuple(tuple(m for m in masks if m & (1 << i)) for i in HIGHS)
    if any(len(rows) != 8 for rows in incident):
        raise ValueError('Wrong eight-spoke degree')
    if set(designated) != set(range(len(supports))) or any(
        supports[r] not in terminals[i] for i, r in enumerate(designated)
    ):
        raise ValueError('Wrong designated support family')
    common = Counter(pair for m in masks for pair in combinations(tuple(vertices(m)), 2))
    if any(common[i, j] == 0 for i, j in combinations(HIGHS, 2) if i ^ 1 != j):
        raise ValueError('Uncovered high pair')
    for i, rows in enumerate(terminals):
        for S in rows:
            if S not in TRANSVERSALS or S & (1 << i) or not S & MATCHING[i]:
                raise ValueError('Invalid terminal support')
            if any((m & S).bit_count() > 2 or (m & S).bit_count() == 1 and m & (1 << i) for m in masks):
                raise ValueError('A mask violates the terminal excess allowance')
            if any(common[tuple(sorted((i, j)))] != 1 for j in vertices(S & ~MATCHING[i])):
                raise ValueError('A selected entrant has an incorrect discarded-low count')
            retained = tuple(m for m in incident[i] if not m & S)
            if len(retained) != 5 or any(sum(bool(m & (1 << j)) for m in retained) > 1
                                       for j in vertices(((1 << 14) - 1) & ~(S | (1 << i)))):
                raise ValueError('Invalid retained-low incidence')
        for m in incident[i]:
            private = tuple(j for j in vertices(m ^ (1 << i)) if common[tuple(sorted((i, j)))] == 1)
            if len(private) > 2 or len(private) == 2 and not any(
                all(S & (1 << j) for j in private) for S in rows
            ):
                raise ValueError('Missing private-pair terminal')
    for i, j in combinations(HIGHS, 2):
        if any(not allows_overlap(i, S, j, T) for S in terminals[i] for T in terminals[j]):
            raise ValueError('Incompatible active terminals')
    for S, (maximum, bounds) in residual_limits().items():
        missed = tuple(m for m in masks if not m & S)
        if len(missed) > maximum or sum(m.bit_count() for m in missed) > bounds.get(len(missed), 5 * len(missed)):
            raise ValueError('A six- or seven-high residual exceeds its budget')
    return sum(deficit_capacities(masks, terminals))


def deficit_capacities(masks, terminals):
    return tuple(5 - m.bit_count() for m in masks if all(
        not m & (1 << i) or all(m & S for S in rows) for i, rows in enumerate(terminals)
    ))


def verify_witnesses(supports, screened):
    if verify_witness(WITNESS_MASKS, WITNESS_TERMINALS, WITNESS_CHOICES) != 0:
        raise ValueError('Unexpected deficit capacity in the first witness')
    if verify_witness(PARITY_MASKS, PARITY_TERMINALS, PARITY_CHOICES) != 5:
        raise ValueError('Unexpected deficit capacity in the second witness')
    with Solver(name='gluecard4') as solver:
        model = FourSupportIncidence(supports, *screened, solver)
        model.residual_bounds()
        model.require_deficit_capacity()
        counts = Counter(WITNESS_MASKS)
        for mask, copies in model.physical_low_copies():
            count = counts.pop(mask, 0)
            if count > len(copies):
                raise ValueError(f'Too many copies of mask {mask}')
            model.cnf.extend([v if index < count else -v] for index, v in enumerate(copies))
        if counts:
            raise ValueError(f'Unknown masks in the first witness: {counts}')
        solver.append_formula(model.cnf)
        if solver.solve():
            raise ValueError('The first fixed mask family admits the required deficit capacity')
    print('Verified both incidence witnesses. The first mask assignment fails the deficit test.', flush=True)


def replay_deficient_lows():
    supports = WITNESS_SUPPORTS
    screened = screen(supports, mark_domains(supports))
    if screened is None:
        raise ValueError('The expected surviving column family failed the pairing screen')
    with Solver(name='gluecard4') as solver:
        model = FourSupportIncidence(supports, *screened, solver)
        model.residual_bounds()
        model.require_deficit_capacity(minimum_deficient=6)
        solver.append_formula(model.cnf)
        print('Testing six distinct deficient lows in the surviving four-support family.', flush=True)
        if not solver.solve():
            print('UNSAT with six distinct deficient lows.', flush=True)
            return
        active = {v for v in solver.get_model() if v > 0}
        masks = [mask for mask, copies in model.physical_low_copies() for v in copies if v in active]
        masks.extend([0] * (53 - len(masks)))
        terminals = tuple(tuple(s for s, v in model.supports[h].items() if v in active) for h in HIGHS)
        designated = tuple(next(r for (i, r), v in model.designated.items() if i == h and v in active)
                           for h in HIGHS)
        verify_witness(masks, terminals, designated)
        eligible = sum(capacity > 0 for capacity in deficit_capacities(masks, terminals))
        if eligible < 6:
            raise ValueError('A surviving projection has fewer than six eligible low copies')
        print('Feasible incidence projection with eligible low count', eligible, flush=True)
        print('Masks:', tuple(masks), flush=True)
        print('Active terminal supports:', terminals, flush=True)
        print('Designated support indices:', designated, flush=True)


def normalized_assignments(columns, domains):
    actions = []
    for p, trans in zip(ROW_ORDERS, COLUMN_ACTIONS, strict=True):
        if tuple(sorted(trans[c] for c in columns)) == columns:
            actions.append((tuple(p.index(i) for i in range(4)),
                            tuple((trans[c], (2 * c >> p[0]) & 1, i) for i, c in enumerate(columns))))
    for picks in product(*domains):
        if len(set(picks)) != 4:
            continue
        for order, moved in actions:
            image = sorted((c, order[picks[2 * i + flip]], order[picks[2 * i + (flip ^ 1)]]) for c, flip, i in moved)
            if tuple(r for _, a, b in image for r in (a, b)) < picks:
                break
        else:
            yield picks


def refute(columns, supports, screened):
    with Solver(name='gluecard4') as solver:
        model = FourSupportIncidence(supports, *screened, solver)
        model.residual_bounds()
        solver.append_formula(model.cnf)
        model.cnf.clear()
        if columns == SPLIT_COLUMNS:
            pending = [tuple(model.designated[h, r] for h, r in enumerate(row))
                       for row in normalized_assignments(columns, screened[0])
                       if all((h, r) in model.designated for h, r in enumerate(row))]
            budget = 8000
            print(columns, 'assignment orbits:', len(pending), flush=True)
            while pending:
                deferred = []
                for literals in pending:
                    solver.conf_budget(budget)
                    verdict = solver.solve_limited(assumptions=literals)
                    if verdict is None:
                        deferred.append(literals)
                    elif verdict:
                        raise ValueError(f'Surviving four-support projection: {columns}, {literals}')
                pending = deferred
                budget *= 2
        elif solver.solve():
            raise ValueError(f'Surviving four-support projection: {columns}')
    print(columns, 'UNSAT', flush=True)


def replay():
    counts = Counter()
    for columns, supports in configurations():
        counts['profiles'] += 1
        domains = mark_domains(supports)
        if not every_support_used(domains, len(supports)):
            continue
        counts['overlap'] += 1
        screened = screen(supports, domains)
        if screened is None:
            continue
        counts['pairing'] += 1
        if columns == SURVIVING_COLUMNS:
            if supports != WITNESS_SUPPORTS:
                raise ValueError('Unexpected normalized support family')
            verify_witnesses(supports, screened)
        else:
            refute(columns, supports, screened)
    if counts != {'profiles': 100, 'overlap': 18, 'pairing': 9}:
        raise ValueError(f'Unexpected four-support census: {counts}')
    print(dict(counts), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--witness-only', action='store_true')
    modes.add_argument('--six-deficient-lows', action='store_true')
    args = parser.parse_args()
    if args.witness_only:
        verify_witnesses(WITNESS_SUPPORTS, screen(WITNESS_SUPPORTS, mark_domains(WITNESS_SUPPORTS)))
    elif args.six_deficient_lows:
        replay_deficient_lows()
    else:
        replay()
