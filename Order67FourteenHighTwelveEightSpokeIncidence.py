"""Low-incidence refutation of the two order-67 eight-mark configurations."""

import argparse
from itertools import combinations

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenTenEightSpokes import TerminalSearch, terminal_choices
from Order67TerminalScreen import vertices


GEOMETRY = ((0, 0, 32, 32, 32, 28), (2, 2, 1, 1, 1, 1), 0, 0, (7, 7, 7, 7, 7, 6))
EXTRA_EDGES = {"bare": (0, 0, 0, 0, 0), "triangle": (6, 5, 3, 0, 0)}
EXPECTED = {
    "bare": (1897208, 4229617, 464, 1075),
    "triangle": (1332401, 2919126, 349, 918),
}


def incidence_formula(record, extra=(), *, native_at_most=None):
    graph, attached, pairs, isolates, low_degrees = record
    bare = explicit_adjacency(graph, attached, pairs) + (0,) * isolates
    low_degrees += (8,) * (14 - len(low_degrees))
    ordinary = tuple(bare[i] | neighbors for i, neighbors in enumerate(extra)) + bare[len(extra):]
    choices = terminal_choices(record, independence=12, coverage=True, ordinary_adj=ordinary)
    search = TerminalSearch(choices)
    domains = {
        mark: tuple(i for i in vertices(domain) if search.accepts_row(i))
        for mark, domain in search.domains.items()
    }
    mask_space = search.masks
    for domain in domains.values():
        if len(domain) == 1:
            mask_space &= choices.allows[domain[0]]
    pool = IDPool()
    clauses = []

    def at_most(literals, bound, option=None):
        if bound < 0:
            clauses.append([] if option is None else [-option])
            return
        if len(literals) <= bound:
            return
        if native_at_most is not None:
            if option is None:
                native_at_most(literals, bound)
            else:
                # The repeated guard raises the sum only when this row is active.
                size = len(literals)
                native_at_most(literals + [option] * (size - bound), size)
            return
        encoding = CardEnc.atmost(literals, bound, vpool=pool).clauses
        clauses.extend(encoding if option is None else ([-option, *row] for row in encoding))

    def exactly(literals, bound, option=None):
        if native_at_most is not None:
            at_most(literals, bound, option)
            at_most([-x for x in literals], len(literals) - bound, option)
            return
        encoding = CardEnc.equals(literals, bound, vpool=pool).clauses
        clauses.extend(encoding if option is None else ([-option, *row] for row in encoding))

    option_var = {i: pool.id(("row", i)) for domain in domains.values() for i in domain}
    for domain in domains.values():
        exactly([option_var[i] for i in domain], 1)
    for i, j in combinations(option_var, 2):
        if choices.options[i][0] != choices.options[j][0] and not search.compatibility_mask(i) & (1 << j):
            clauses.append([-option_var[i], -option_var[j]])

    copies = {}
    for i in vertices(mask_space):
        limit = min(low_degrees[v] for v in vertices(choices.masks[i]))
        copies[i] = [pool.id(("low", i, k)) for k in range(limit)]
        clauses.extend([-b, a] for a, b in zip(copies[i], copies[i][1:]))
    singleton = {
        v: [pool.id(("singleton", v, k)) for k in range(degree)]
        for v, degree in enumerate(low_degrees)
    }
    incident = {
        v: tuple(i for i in copies if choices.masks[i] & (1 << v))
        for v in range(14)
    }
    for v, degree in enumerate(low_degrees):
        exactly([*singleton[v], *(x for i in incident[v] for x in copies[i])], degree)
    at_most([x for group in (*copies.values(), *singleton.values()) for x in group], 53)
    for claim in choices.required:
        clauses.append([copies[i][0] for i in vertices(claim & mask_space)])

    doubled = {}
    for i, option in option_var.items():
        mark, row = choices.options[i]
        admitted = mask_space & choices.allows[i]
        clauses.extend([-option, -copies[k][0]] for k in vertices(mask_space & ~admitted))
        if 0 < row.low_excess <= 2:
            weighted = []
            for k in vertices(admitted):
                cost = (choices.masks[k] & row.support).bit_count() - 2
                if cost < 1:
                    continue
                weighted.extend(copies[k])
                if cost == 2:
                    for x in copies[k]:
                        if x not in doubled:
                            alias = pool.id(("extra excess", x))
                            doubled[x] = alias
                            clauses.extend(([-alias, x], [alias, -x]))
                        weighted.append(doubled[x])
            at_most(weighted, row.low_excess, option)
        if not row.full_growth:
            continue
        discarded = [k for k in incident[mark] if admitted & (1 << k) and choices.masks[k] & row.support]
        discarded_copies = [x for k in discarded for x in copies[k]]
        entrants = row.support & ~bare[mark]
        # Each removed low sees two entrants. With at most one weak entrant,
        # at least one contact of every removed low is bare and recorded here.
        few_weak_entrants = (entrants & ~choices.low_good).bit_count() <= 1
        if few_weak_entrants:
            exactly(discarded_copies, row.slots, option)
        else:
            at_most(discarded_copies, row.slots, option)
        for entrant in vertices(entrants & choices.low_good):
            witnesses = [copies[k][0] for k in discarded if choices.masks[k] & (1 << entrant)]
            clauses.append([-option, *witnesses])
        if row.low_excess > 1 or not few_weak_entrants:
            continue
        for peer in range(14):
            if peer == mark or row.support & (1 << peer):
                continue
            budget = row.low_excess + max(0, 2 - (bare[peer] & row.support).bit_count())
            retained = [
                x for k in incident[mark] if admitted & (1 << k)
                and choices.masks[k] & (1 << peer) and not choices.masks[k] & row.support
                for x in copies[k]
            ]
            at_most(retained, budget, option)
    return clauses, pool.top, len(option_var), len(copies)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shape", choices=EXTRA_EDGES)
    parser.add_argument("solver", choices=("cadical195", "glucose42"))
    args = parser.parse_args()
    clauses, variables, options, masks = incidence_formula(GEOMETRY, EXTRA_EDGES[args.shape])
    size = variables, len(clauses), options, masks
    if size != EXPECTED[args.shape]:
        raise ValueError(f"Unexpected incidence formula size: {size}")
    print(args.shape, "rank choices", options, "nonsingleton masks", masks, flush=True)
    print("variables, clauses:", variables, len(clauses), flush=True)
    with Solver(name=args.solver, bootstrap_with=clauses) as solver:
        clauses.clear()
        if solver.solve():
            raise ValueError(f"{args.solver} found a surviving incidence projection")
    print(args.solver, "UNSAT", flush=True)


if __name__ == "__main__":
    main()
