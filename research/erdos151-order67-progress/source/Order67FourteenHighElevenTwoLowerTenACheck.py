"""Full low-incidence check for ten A with two lower-grade highs."""

from collections import defaultdict
from itertools import combinations
from sys import argv

import Order67FourteenHighElevenEightARows as ROWS
import Order67FourteenHighElevenSevenAHigh as HIGH


A = tuple(range(10))
D = (10, 11)
W = (12, 13)
SHAPES = ((10,), (6, 4), (5, 5), (4, 6), (3, 7), (2, 8), (2, 4, 4), (1, 9), (1, 5, 4))


def bare_graph(shape):
    path, *cycles = shape
    edges = [(i, i + 1) for i in range(path - 1)]
    edges.extend(((0, D[0]), (path - 1, D[1])))
    edges.extend((d, w) for d in D for w in W)
    offset = path
    for length in cycles:
        edges.extend((offset + i, offset + (i + 1) % length) for i in range(length))
        offset += length
    return HIGH.add_edges([0] * 14, edges)



class FullScreen(ROWS.RowScreen):
    def __init__(self, graph, a_options, t_options):
        super().__init__(graph, {}, 0)
        self.rows_by_high = defaultdict(list)
        self.states = []
        for options in (a_options, t_options):
            for mark, supports in options.items():
                group = []
                for support in supports:
                    crossings = [(graph[h] & support).bit_count() for h in range(14)]
                    available = (0 if mark in A else
                                 2 - sum(max(0, crossings[h] - 2) for h in range(14) if h != mark))
                    group.append((mark, support, crossings, available))
                self.states.append(group)
        grade_nine = A + D
        for size in range(1, 6):
            for vertices in combinations(grade_nine, size):
                row = HIGH.mask(vertices)
                if any(graph[v] & row for v in vertices):
                    continue
                if any(not any(self.compatible(row, state) for state in group)
                       for group in self.states):
                    continue
                bound = (7 if vertices[0] in A else 6) if size == 1 else 3
                for i in range(bound):
                    flag = self.pool.id(('full', row, i))
                    self.rows.append((row, flag))
                    if i:
                        self.clauses.append([-flag, self.pool.id(('full', row, i - 1))])
                    for v in vertices:
                        self.rows_by_high[v].append(flag)

    def row_cost(self, row, state):
        mark, support, crossings, _ = state
        selected = (row & support).bit_count()
        if row & (1 << mark) and not selected:
            return sum(crossings[h] >= 2 for h in HIGH.vertex_ids(row & ~(1 << mark)))
        return max(0, selected - 2)

    def compatible(self, row, state):
        mark, support, _, available = state
        if row & (1 << mark) and (row & support).bit_count() == 1:
            return False
        return self.row_cost(row, state) <= available

    def exact(self, literals, degree, guard=None):
        self.at_most(literals, degree, guard)
        self.at_most([-literal for literal in literals], len(literals) - degree, guard)

    def setup(self):
        self.at_most([flag for _, flag in self.rows], 53)
        for v in A + D:
            self.exact(self.rows_by_high[v], 7 if v in A else 6)
        for group in self.states:
            choices = []
            for state in group:
                mark, support, crossings, available = state
                choice = self.pool.id(('terminal', mark, support))
                choices.append(choice)
                shortages = defaultdict(list)
                witnesses = defaultdict(list)
                new = tuple(HIGH.vertex_ids(support & ~self.graph[mark]))
                costs = []
                discarded = []
                for row, flag in self.rows:
                    if not self.compatible(row, state):
                        self.clauses.append([-choice, -flag])
                        continue
                    cost = self.row_cost(row, state)
                    for i in range(cost):
                        alias = self.pool.id(('cost', mark, support, flag, i))
                        self.clauses.extend(([-flag, alias], [-alias, flag]))
                        costs.append(alias)
                    if not row & (1 << mark):
                        continue
                    if row & support:
                        discarded.append(flag)
                        for v in new:
                            if row & (1 << v):
                                witnesses[v].append(flag)
                    elif mark in A:
                        for v in HIGH.vertex_ids(row & ~(1 << mark)):
                            shortages[v].append(flag)
                self.exact(discarded, 2, choice)
                for v in new:
                    if mark in A:
                        self.exactly_one(witnesses[v], choice)
                    else:
                        self.clauses.append([-choice, *witnesses[v]])
                for v, flags in shortages.items():
                    self.at_most(flags, 2 - crossings[v], choice)
                self.at_most(costs, available, choice)
            self.exactly_one(choices)


if __name__ == '__main__':
    shapes = [tuple(map(int, shape.split(','))) for shape in argv[1:]] or SHAPES
    no_a_support = {(5, 5), (3, 7)}
    for shape in shapes:
        graph = bare_graph(shape)
        degrees = [neighbors.bit_count() for neighbors in graph]
        a_options = HIGH.a_probe_options(graph, degrees, 2, A, D)
        t_options = {v: HIGH.t_probe_options(graph, degrees, v, W) for v in D}
        if (not a_options) != (shape in no_a_support):
            raise AssertionError(f'Unexpected A supports for shape {shape}')
        if not a_options:
            print(shape, 'no A support', flush=True)
            continue
        if not all(t_options.values()):
            raise AssertionError(f'Unexpected missing T supports for shape {shape}')
        screen = FullScreen(graph, a_options, t_options)
        screen.setup()
        print(shape, len(screen.rows), len(screen.clauses), flush=True)
        status = {solver: screen.solve(solver) for solver in ('cadical195', 'glucose42')}
        print(status, flush=True)
        if not all(result is False for result in status.values()):
            raise AssertionError(f'Unexcluded projected rows for shape {shape}')
