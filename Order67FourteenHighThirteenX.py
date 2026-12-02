"""Necessary high projections when thirteen of the fourteen highs are X."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from typing import NamedTuple


X = tuple(range(13))
Q = 13
X_MASK = (1 << Q) - 1
ALL = (1 << (Q + 1)) - 1
EXPECTED_HIGH = {
    0: (5, 15, 15, 9),
    2: (12, 48, 0, 0),
    4: (10, 60, 18, 16),
    6: (5, 30, 6, 0),
    8: (1, 4, 0, 0),
}
EXPECTED_INCIDENCE = {
    ((4, 4, 5), ()), ((4, 9), ()), ((13,), ()),
    ((7,), (3, 3)), ((5,), (3, 5)), ((4,), (3, 6)), ((4,), (4, 5)),
    ((), (3, 10)), ((), (4, 9)), ((), (5, 8)), ((), (6, 7)),
}


def mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def partitions(total, least):
    if total == 0:
        yield ()
    for size in range(least, total + 1):
        for remaining in partitions(total - size, size):
            yield (size,) + remaining


def high_graphs():
    for path_total in range(14):
        for paths in partitions(path_total, 3):
            for cycles in partitions(13 - path_total, 4):
                graph = [0] * 14
                start = 0
                for sizes, is_cycle in ((cycles, True), (paths, False)):
                    for size in sizes:
                        last = start + size - 1
                        for v in range(start, last):
                            graph[v] |= 1 << (v + 1)
                            graph[v + 1] |= 1 << v
                        if is_cycle:
                            graph[start] |= 1 << last
                            graph[last] |= 1 << start
                        else:
                            graph[Q] |= mask((start, last))
                            graph[start] |= 1 << Q
                            graph[last] |= 1 << Q
                        start = last + 1
                assert all(graph[v].bit_count() == 2 for v in X)
                yield cycles, paths, tuple(graph)


class Option(NamedTuple):
    support: int
    low: int
    swaps: int
    exclusive: int
    cover: int


def domains(graph, c):
    h = graph[Q].bit_count()
    b = c + h
    pure = X_MASK | (1 << Q if (b, c) in ((8, 8), (10, 6), (10, 7), (11, 6), (11, 7)) else 0)
    options = [[] for _ in X]
    for n, t, target, allowance in ((12, 6, 60, 4), (13, 7, 70, 0), (13, 8, 75, 1)):
        for vertices in combinations(range(14), t):
            support = mask(vertices)
            with_q = bool(support & (1 << Q))
            grade = 10 * t + ((b - 10) if with_q else 0)
            delta = (8 - c) if with_q else 0
            if grade < target or delta > allowance or any(graph[v] & support for v in vertices):
                continue
            outside = ALL ^ support
            crossings = tuple((v, (graph[v] & support).bit_count()) for v in members(outside))
            excess = sum(max(0, degree - 2) for _, degree in crossings)
            shortage = sum(max(0, 2 - degree) for _, degree in crossings)
            low = min(grade - target - excess, allowance - delta - shortage)
            if low < 0:
                continue
            exclusive = 18 - n - (allowance - delta)
            retained = 18 - n
            residual = 3 if n == 12 else 0
            cover = 5 * (n - t) - retained + residual + (14 - n) * (support & X_MASK).bit_count()
            row = Option(support, low, n-10, exclusive, cover)
            # A candidate center contributes zero to the preceding exterior crossing sums.
            for v, degree in crossings:
                if v in X and degree == 2:
                    options[v].append(row)
    return pure, tuple(tuple(domain) for domain in options)


def find_joint(options, pure, incidence_bound):
    @cache
    def compatible(i, first, j, second):
        common = (first.support & second.support & pure).bit_count()
        return (not first.support & (1 << j) or common <= first.low + second.swaps) and (
            not second.support & (1 << i) or common <= second.low + first.swaps)

    def search(current, chosen, total, bound):
        if not current:
            return chosen if total <= bound else None
        if any(not rows for rows in current.values()):
            return None
        if total + sum(min(row.exclusive for row in rows) for rows in current.values()) > bound:
            return None
        i = min(current, key=lambda v: len(current[v]))
        for row in current[i]:
            limit = min(bound, row.cover + row.exclusive)
            filtered = {j: tuple(peer for peer in rows if compatible(i, row, j, peer))
                        for j, rows in current.items() if j != i}
            result = search(filtered, chosen + ((i, row),), total + row.exclusive, limit)
            if result is not None:
                return result
        return None

    return search(dict(zip(X, options)), (), 0, incidence_bound)


class Incidence:
    """Encode the zero-excess twelves at the thirteen X marks."""

    def __init__(self, graph, options):
        from pysat.card import CardEnc
        from pysat.formula import IDPool

        self.cardinal = CardEnc
        self.pool = IDPool()
        self.clauses = []
        self.graph = graph
        order = len(graph) if graph[Q] else len(X)
        self.rows = {}
        copies = 2 if graph[Q] else 1
        # Singletons provide no bound or witness used by this relaxation.
        for size in range(2, 6):
            for vertices in combinations(range(order), size):
                row = mask(vertices)
                if any(graph[v] & row for v in vertices):
                    continue
                self.rows[row] = [self.pool.id(('low', row, i)) for i in range(copies)]
                self.clauses.extend([-later, previous] for previous, later in
                                    zip(self.rows[row], self.rows[row][1:]))
        self.by_mark = [{row: copies for row, copies in self.rows.items() if row & (1 << i)}
                        for i in range(order)]
        if any(row.low or row.swaps != 2 for choices in options for row in choices):
            raise ValueError('Unexpected terminal outside the zero-excess XII scopes')
        self.supports = [{row.support: self.pool.id(('support', i, row.support)) for row in choices}
                         for i, choices in enumerate(options)]
        for choices in self.supports:
            self.clauses.append(list(choices.values()))
        for i, j in combinations(X, 2):
            for first, a in self.supports[i].items():
                for second, b in self.supports[j].items():
                    if (first & (1 << j) or second & (1 << i)) and (first & second).bit_count() > 2:
                        self.clauses.append([-a, -b])

        self.privacy()
        for i, choices in enumerate(self.supports):
            for support, active in choices.items():
                self.terminal(i, support, active, order)

    def atmost(self, literals, bound, active=None):
        if len(literals) <= bound:
            return
        rows = self.cardinal.atmost(literals, bound, vpool=self.pool).clauses
        self.clauses.extend(rows if active is None else [[-active, *row] for row in rows])

    def privacy(self):
        unique = {}
        for i, j in combinations(X, 2):
            if self.graph[i] & (1 << j) or self.graph[i] & self.graph[j]:
                continue
            copies = [a for row, variables in self.by_mark[i].items() if row & (1 << j)
                      for a in variables]
            self.clauses.append(copies)
            exact_one = self.pool.id(('unique', i, j))
            unique[i, j] = exact_one
            self.atmost(copies, 1, exact_one)
            if len(copies) < 2:
                self.clauses.append([exact_one])
            else:
                self.clauses.extend([exact_one, *clause] for clause in
                                    self.cardinal.atleast(copies, 2, vpool=self.pool).clauses)
        for i in X:
            for row, copies in self.by_mark[i].items():
                eligible = [(j, unique[min(i, j), max(i, j)]) for j in members(row ^ (1 << i))
                            if (min(i, j), max(i, j)) in unique]
                for triple in combinations(eligible, 3):
                    self.clauses.append([-copies[0], *(-a for _, a in triple)])
                for (j, a), (k, b) in combinations(eligible, 2):
                    need = mask((j, k))
                    witnesses = [v for support, v in self.supports[i].items() if support & need == need]
                    self.clauses.append([-copies[0], -a, -b, *witnesses])

    def terminal(self, i, support, active, order):
        retained = {}
        for row, copies in self.rows.items():
            count = (row & support).bit_count()
            incident = bool(row & (1 << i))
            if count >= 3 or (incident and count == 1):
                self.clauses.append([-active, -copies[0]])
            elif incident and count == 0:
                retained[row] = copies
        for v in members(support & ~self.graph[i]):
            pair = [a for row, copies in self.by_mark[i].items() if row & (1 << v) for a in copies]
            self.clauses.append([-active, *pair])
            self.atmost(pair, 1, active)
        outside = ((1 << order) - 1) & ~(support | (1 << i))
        for j in members(outside):
            cross = (self.graph[j] & support).bit_count()
            lows = [a for row, copies in retained.items() if row & (1 << j) for a in copies]
            self.atmost(lows, 2 - cross, active)

    def solve(self, solver_name):
        from pysat.solvers import Solver

        with Solver(name=solver_name, bootstrap_with=self.clauses) as solver:
            return solver.solve()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', default='cadical195')
    args = parser.parse_args()
    by_degree = defaultdict(Counter)
    incidence_checked = set()
    for cycles, paths, graph in high_graphs():
        h = graph[Q].bit_count()
        counts = by_degree[h]
        counts['graphs'] += 1
        for c in range(9):
            if not 6 <= c + h <= 11 or (h, c) == (2, 8):
                continue
            counts['labels'] += 1
            pure, options = domains(graph, c)
            if all(options):
                counts['local'] += 1
            solution = find_joint(options, pure, (265 - 104 - c) // 4)
            if solution is None:
                continue
            counts['joint'] += 1
            if (h, c) == (4, 7):
                # A sole Y cannot reach grade 62 at twelve, and eight X can't
                # be independent with only 2*5+4 available high edge slots.
                continue
            if h != 0 and (h, c) != (4, 6):
                raise ValueError(('Unexpected degree and spoke count', cycles, paths, h, c))
            shape = cycles, paths
            if shape in incidence_checked:
                continue
            # When h=0, Q is omitted in every option and projected out of low rows.
            model = Incidence(graph, options)
            if model.solve(args.solver):
                raise ValueError(('Unexpected satisfiable incidence screen', cycles, paths, h, c))
            incidence_checked.add(shape)
            print('unsatisfiable', cycles, paths, h, model.pool.top, len(model.clauses), flush=True)
    rows = {h: tuple(counts[key] for key in ('graphs', 'labels', 'local', 'joint'))
            for h, counts in sorted(by_degree.items())}
    if rows != EXPECTED_HIGH or incidence_checked != EXPECTED_INCIDENCE:
        raise ValueError(('Unexpected census', rows, incidence_checked))
    for h, row in rows.items():
        print('high census', h, row, flush=True)


if __name__ == '__main__':
    main()
