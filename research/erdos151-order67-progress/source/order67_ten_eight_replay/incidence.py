"""Bare-low incidence SAT checks for the ten-eight-spoke high projections."""

from itertools import combinations

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

import Order67FourteenHighThirteenDegreeNineTwelveEightIncidence as prior
from Order67FourteenHighThirteenDegreeNineManyEight import bits, independent_masks, members
from Order67TerminalScreen import ALL, FLOOR
from projection import H, append_possible, known_good, maximum_options, necessary_options, support_parameters


def solve_pure(residue, backend):
    neigh, c, domains = necessary_options(residue)
    para = tuple(support_parameters(neigh, c))
    if (any(neigh[v].bit_count() + c[v] != 9 for v in H)
            or any(not rows or any((n, r, a) != (12, 5, 0) for _, n, r, a, _ in rows)
                   for rows in domains.values())
            or max(row[1] for row in para) != 8
            or any(append_possible(para, neigh, c, v, high=kind) for v in range(4) for kind in (False, True))):
        raise ValueError(f'Unexpected projection in the pure XII replay: {residue}')
    leaf_mask = bits(domains)

    class Incidence(prior.Incidence):
        def build_supports(self):
            super().build_supports()
            for v, choices in self.supports.items():
                good = {row[0] for row in domains[v]}
                for support in set(choices) - good:
                    self.cnf.append([-choices.pop(support)])

        def build_rows(self):
            for row in independent_masks(neigh, range(2, 6)):
                count = 2 if row & leaf_mask else min(c[v] for v in members(row))
                copies = tuple(self.variables.id(('low', row, k)) for k in range(count))
                self.rows[row] = copies
                self.cnf.extend([-later, earlier] for earlier, later in zip(copies, copies[1:]))
                for i in members(row):
                    self.incident[i].append((row, copies))
            for i, rows in self.incident.items():
                self.at_most([x for _, copies in rows for x in copies], c[i])
            for i, options in self.supports.items():
                for support, opt in options.items():
                    enters = {v: [] for v in members(support & ~neigh[i])}
                    for row, copies in self.rows.items():
                        contacts = row & support
                        count = contacts.bit_count()
                        if count > 2 or (count == 1 and row & (1 << i)):
                            self.cnf.append([-opt, -copies[0]])
                        elif count == 2 and row & (1 << i):
                            for v in members(contacts):
                                enters[v].extend(copies)
                    for copies in enters.values():
                        self.cnf.append([-opt, *copies])
                        self.at_most(copies, 1, opt)
                    for j in H:
                        if support & (1 << j) or i == j:
                            continue
                        retained = [x for row, copies in self.incident[i]
                                    if row & (1 << j) and not row & support for x in copies]
                        self.at_most(retained, 2 - (neigh[j] & support).bit_count(), opt)
            maxima = []
            for support, t, _, deficit, _, excess, shortage, _ in para:
                if t != 8 or deficit + shortage > 6 or excess > 2:
                    continue
                opt = self.variables.id(('maximum', support))
                maxima.append(opt)
                weighted = []
                for row, copies in self.rows.items():
                    cost = (row & support).bit_count() - 2
                    if cost > 2 - excess:
                        self.cnf.append([-opt, -copies[0]])
                    elif cost > 0:
                        for x in copies:
                            weighted.append(x)
                            if cost == 2:
                                alias = self.variables.id(('double', opt, x))
                                self.cnf.extend(([-alias, x], [alias, -x]))
                                weighted.append(alias)
                self.at_most(weighted, 2 - excess, opt)
            self.cnf.append(maxima)

    instance = Incidence(neigh, tuple(domains))
    size = instance.variables.top, len(instance.cnf)
    print(f'Pure formula (variables, clauses): {size}', flush=True)
    with Solver(name=backend, bootstrap_with=instance.cnf) as solver:
        if solver.solve():
            raise ValueError(f'{backend} found a pure incidence projection for {residue}')
    return size


def can_append_target(params, neigh, c, v, w, *, maximum_order=13):
    h = neigh[v].bit_count()
    b = h + c[v]
    if b < 7:
        return True
    for support, t, grade, deficit, cut, excess, shortage, _ in params:
        if v not in cut:
            continue
        kept_high = cut[v]
        lost_high = h - kept_high + (w in cut)
        off_excess = excess - max(0, kept_high - 2)
        off_shortage = shortage - max(0, 2 - kept_high)
        for n in range(max(9, b + 1, t), maximum_order + 1):
            moves = n - b - 1
            if lost_high > moves or t > h + 1 + 2 * moves - lost_high:
                continue
            r = max(0, c[v] - moves + lost_high)
            if t + r > n:
                continue
            if (5 * (n - t) + grade - max(0, r + kept_high - 2) - off_excess >= FLOOR[n]
                and 5 * n + 28 + t - r - deficit - off_shortage >= FLOOR[n]):
                return True
    return False


def solve_counted(residue, backend, domain_filter=None, maximum_filter=None, *,
                  private=False, orders=(11, 12, 13), maximum_order=13):
    orders = tuple(n for n in orders if n <= maximum_order)
    neigh, c, domains = necessary_options(residue, orders=orders)
    if domain_filter is not None:
        domains = {v: tuple(choice for choice in rows if domain_filter(v, choice))
                   for v, rows in domains.items()}
    parameters = tuple(support_parameters(neigh, c, sizes=range(maximum_order + 1)))
    good_low = known_good(neigh, c, parameters, domains, high=False, maximum_order=maximum_order)
    good_high = known_good(neigh, c, parameters, domains, high=True, maximum_order=maximum_order)
    possible_nonbare_edges = set()
    if private:
        if not all(neigh[v].bit_count() == 1 for v in domains):
            raise ValueError('Private-pair screen here requires only V marks')
        for v, w in combinations((v for v in H if v not in domains), 2):
            pair = (1 << v) | (1 << w)
            if pair & good_high or neigh[v] & (1 << w) or neigh[v] & neigh[w]:
                continue
            if (can_append_target(parameters, neigh, c, v, w, maximum_order=maximum_order) and
                can_append_target(parameters, neigh, c, w, v, maximum_order=maximum_order)):
                possible_nonbare_edges.add((v, w))
    lows = tuple(independent_masks(neigh, range(1, 6)))
    raw_max = tuple((support, slack) for support, slack in maximum_options(parameters, maximum_order)
                    if maximum_filter is None or maximum_filter(support))
    mark_checks = {}
    for v, choices in domains.items():
        h = neigh[v].bit_count()
        b = h + c[v]
        mark_checks[v] = tuple((support, allowance,
                                support.bit_count() == h + 2 * (n - b) and not support & ~neigh[v] & ~good_low)
                               for support, n, _, allowance, _ in choices)

    def limit(low):
        bound = min(c[v] for v in members(low))
        if not bound:
            return bound
        for v, variants in mark_checks.items():
            best = 0
            for support, a, exact_good in variants:
                hits = (low & support).bit_count()
                take = bound if hits <= 2 else min(bound, a // (hits - 2))
                if exact_good and low & (1 << v):
                    if hits == 1:
                        take = 0
                    elif hits and a <= 3:
                        take = min(take, 1)
                    elif hits == 0 and low & ~(1 << v):
                        for w in members(low & ~(1 << v)):
                            take = min(take, max(0, 2 - (neigh[w] & support).bit_count()) + a)
                best = max(best, take)
                if best == bound:
                    break
            bound = best
            if not bound:
                return 0
        return max((bound if (hits := (low & support).bit_count()) <= 2 else min(bound, allowance // (hits - 2))
                    for support, allowance in raw_max), default=0)
    pool = IDPool()
    with Solver(name=backend) as solver:
        nclauses = 0

        def clause(lits):
            nonlocal nclauses
            nclauses += 1
            solver.add_clause(list(lits))

        def conditional_count(lits, bound, active=None, *, lower=False, equal=False):
            lits = list(lits)
            if lower:
                bound = len(lits) - bound
                lits = [-v for v in lits]
            if bound < 0 or (equal and bound > len(lits)):
                clause(() if active is None else (-active,))
                return
            if bound >= len(lits) and not equal:
                return
            method = CardEnc.equals if equal else CardEnc.atmost
            if equal and bound == len(lits):
                elements = ([v] for v in lits)
            else:
                elements = method(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses
            for row in elements:
                clause(row if active is None else (*row, -active))

        # All physical nonempty low masks, with contiguous occupancy for copies.
        copies = {low: tuple(pool.id(('low', low, i)) for i in range(count))
                  for low in lows if (count := limit(low))}
        for variables in copies.values():
            for v, w in zip(variables, variables[1:]):
                clause((-w, v))
        for v in H:
            if c[v]:
                conditional_count((id for low, row in copies.items() if low & (1 << v) for id in row),
                                  c[v], equal=True)
        conditional_count((id for row in copies.values() for id in row), 53)

        required = set()
        for v in domains:
            for w in members(good_low & ~(1 << v)):
                if neigh[v] & (1 << w) or neigh[v] & neigh[w]:
                    continue
                if neigh[v]:
                    mate, = members(neigh[v])
                    if private:
                        if tuple(sorted((mate, w))) in possible_nonbare_edges:
                            continue
                    elif not (good_high & (1 << w) or neigh[v] & good_high):
                        continue
                if not neigh[v] and not good_high & (1 << v):
                    continue
                required.add((min(v, w), max(v, w)))
        for v, w in sorted(required):
            pair = (1 << v) | (1 << w)
            clause(row[0] for low, row in copies.items() if row and low & pair == pair)

        unique = {}
        if private:
            for v, w in sorted(required):
                pair = (1 << v) | (1 << w)
                variables = [x for low, row in copies.items() if low & pair == pair for x in row]
                flag = pool.id(('unique low', v, w))
                unique[v, w] = flag
                conditional_count(variables, 1, flag)
                conditional_count(variables, 2, -flag, lower=True)

        # A weight w uses w occupancy aliases so the sequential encoder sees distinct literals.
        weighted_cache = {}

        def contributions(support):
            if support not in weighted_cache:
                total = []
                for low, row in copies.items():
                    extra = (low & support).bit_count() - 2
                    if extra > 0 and row:
                        for variable in row:
                            total.append((variable, extra))
                weighted_cache[support] = total
            return weighted_cache[support]

        def bounded_excess(terms, allowance, active):
            literals = []
            for i, (variable, weight) in enumerate(terms):
                if weight > allowance:
                    clause((-active, -variable))
                    continue
                literals.append(variable)
                for j in range(1, weight):
                    alias = pool.id(('weight', active, i, j))
                    clause((-alias, variable))
                    clause((alias, -variable))
                    literals.append(alias)
            conditional_count(literals, allowance, active)

        variants = {}
        for v, choices in domains.items():
            marks = [(pool.id(('support', v, i)), *params) for i, params in enumerate(choices)]
            variants[v] = marks
            clause(m[0] for m in marks)
            if not private:
                conditional_count((m[0] for m in marks), 1)
            h = neigh[v].bit_count()
            b = h + c[v]
            for active, support, n, r, allowance, _ in marks:
                entrants = support & ~neigh[v]
                exact = support.bit_count() == h + 2 * (n - b)
                exact_good = exact and not entrants & ~good_low
                originals = {low: ids for low, ids in copies.items() if low & (1 << v) and low & support}
                if exact:
                    for w in members(entrants & good_low):
                        clause((-active, *(row[0] for low, row in originals.items() if row and low & (1 << w))))
                    conditional_count((literal for ids in originals.values() for literal in ids), c[v] - r,
                                      active, equal=exact_good)
                if exact_good:
                    for low, row in originals.items():
                        if row and (low & support).bit_count() == 1:
                            clause((-row[0], -active))
                    for w in members((ALL ^ support) & ~(1 << v)):
                        contacts = tuple(id for low, row in copies.items() if low & (1 << v) and
                                         low & (1 << w) and not low & support for id in row)
                        maximum = max(0, 2 - (neigh[w] & support).bit_count()) + allowance
                        conditional_count(contacts, maximum, active)
                bounded_excess(contributions(support), allowance, active)

        if private:
            for i in domains:
                for low, ids in copies.items():
                    if not low & (1 << i):
                        continue
                    private_at = [(j, unique[key]) for j in members(low ^ (1 << i))
                                  if (key := tuple(sorted((i, j)))) in unique]
                    for triple in combinations(private_at, 3):
                        clause((-ids[0], *(-flag for _, flag in triple)))
                    for (v, p), (w, q) in combinations(private_at, 2):
                        pair = (1 << v) | (1 << w)
                        slots = tuple(active for active, support, *_ in variants[i] if support & pair == pair)
                        clause((-ids[0], -p, -q, *slots))

        for i, j in combinations(domains, 2):
            for left, s, _, _, a, bound in variants[i]:
                for right, t, _, _, b, right_bound in variants[j]:
                    common = (s & t & good_low).bit_count()
                    if ((s & (1 << j) and common > a + right_bound) or
                        (t & (1 << i) and common > b + bound)):
                        clause((-left, -right))

        maximum = []
        for support, slack in raw_max:
            status = pool.id(('maximum', support))
            maximum.append(status)
            bounded_excess(contributions(support), slack, status)
        clause(maximum)
        conditional_count(maximum, 1)
        size = len(copies), sum(map(len, copies.values())), pool.top, nclauses
        print(f'Counted formula (masks, copies, variables, clauses): {size}', flush=True)
        if solver.solve():
            raise ValueError(f'{backend} found a counted incidence projection for {residue}')
        return size
