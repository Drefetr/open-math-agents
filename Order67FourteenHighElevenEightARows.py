"""Test necessary conditions on discarded A-neighbor lows."""

from collections import Counter
from itertools import combinations, permutations, product
from json import dumps
from sys import argv

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

import Order67FourteenHighElevenEightAHigh as HIGH


A, D, W, ALL = HIGH.A, HIGH.D, HIGH.W, HIGH.ALL
AM = HIGH.AM
mask, vertex_ids = HIGH.mask, HIGH.vertex_ids


def cycle_order(graph, start, first, component):
    order = [start, first]
    while True:
        next_vertex = next(vertex_ids(graph[order[-1]] & component
                                      & ~(1 << order[-2])))
        if next_vertex == start:
            return tuple(order)
        order.append(next_vertex)


def component_orders(graph, component):
    vertices = tuple(vertex_ids(component))
    if len(vertices) == 1:
        return False, (vertices,)
    endpoints = tuple(v for v in vertices if (graph[v] & component).bit_count() == 1)
    if endpoints:
        order = [endpoints[0]]
        remaining = component ^ (1 << endpoints[0])
        while remaining:
            vertex = next(vertex_ids(graph[order[-1]] & remaining))
            order.append(vertex)
            remaining ^= 1 << vertex
        return False, (tuple(order), tuple(reversed(order)))
    return True, tuple(
        cycle_order(graph, vertex, first, component)
        for vertex in vertices
        for first in vertex_ids(graph[vertex] & component)
    )


def a_orders(graph, a_mask=AM):
    unvisited = a_mask
    components = []
    while unvisited:
        pending = unvisited & -unvisited
        component = 0
        while pending:
            vertex = next(vertex_ids(pending))
            component |= 1 << vertex
            pending = (pending | (graph[vertex] & a_mask)) & ~component
        is_cycle, orders = component_orders(graph, component)
        components.append(((is_cycle, component.bit_count()), orders))
        unvisited ^= component
    sorted_types = tuple(sorted(kind for kind, _ in components))
    for arrangement in permutations(components):
        if tuple(kind for kind, _ in arrangement) != sorted_types:
            continue
        for orders in product(*(options for _, options in arrangement)):
            yield sum(orders, ())


def canonical_key(row):
    graph = row["graph"]
    key = None
    for order in a_orders(graph):
        parent_masks = {
            parent: mask(index for index, a in enumerate(order)
                         if graph[parent] & (1 << a))
            for parent in D
        }
        for d_order in permutations(D):
            w_masks = sorted(
                mask(index for index, d in enumerate(d_order)
                     if graph[w] & (1 << d))
                for w in W
            )
            label = (*[parent_masks[parent] for parent in d_order], *w_masks)
            if key is None or label < key:
                key = label
    return row["shape"], key


class RowScreen:
    def __init__(self, graph, a_options, a_mask=AM):
        self.graph = graph
        self.pool = IDPool()
        self.clauses = []
        self.rows = []
        a_probes = []
        for mark_text, options in a_options.items():
            mark = int(mark_text)
            for support in options:
                a_probes.append((mark, support, support & ~graph[mark]))
        for order in (3, 4, 5):
            for vertices in combinations(range(14), order):
                row = mask(vertices)
                if not row & a_mask or any(graph[v] & row for v in vertices):
                    continue
                if any(row & (1 << mark) and (row & entrants).bit_count() == 2
                       for mark, _, entrants in a_probes):
                    self.rows.append((row, self.pool.id(("row", row))))

    def at_most(self, literals, bound, guard=None):
        if len(literals) <= bound:
            return
        reason = [] if guard is None else [-guard]
        if bound < 0:
            self.clauses.append(reason)
            return
        encoded = CardEnc.atmost(
            lits=literals, bound=bound, vpool=self.pool,
            encoding=EncType.seqcounter,
        )
        self.clauses.extend(reason + clause for clause in encoded.clauses)

    def exactly_one(self, literals, guard=None):
        clause = [] if guard is None else [-guard]
        self.clauses.append(clause + literals)
        self.at_most(literals, 1, guard)

    def incidence_bounds(self):
        for vertex in range(14):
            bound = (8 if vertex in W else 9) - self.graph[vertex].bit_count()
            uses = [literal for row, literal in self.rows if row & (1 << vertex)]
            self.at_most(uses, bound)

    def a_probes(self, a_options):
        for mark_text, options in a_options.items():
            mark = int(mark_text)
            states = []
            for support in options:
                state = self.pool.id(("a", mark, support))
                states.append(state)
                crossings = [
                    (self.graph[h] & support).bit_count() for h in range(14)
                ]
                entrants = tuple(vertex_ids(support & ~self.graph[mark]))
                witnesses = {vertex: [] for vertex in entrants}
                retained = {h: [] for h in range(14) if h != mark}
                for row, flag in self.rows:
                    selected_count = (row & support).bit_count()
                    if selected_count > 2:
                        self.clauses.append([-state, -flag])
                    elif row & (1 << mark):
                        if selected_count == 1:
                            self.clauses.append([-state, -flag])
                        elif selected_count == 2:
                            for vertex in entrants:
                                if row & (1 << vertex):
                                    witnesses[vertex].append(flag)
                        else:
                            for h in vertex_ids(row & ~(1 << mark)):
                                retained[h].append(flag)
                for uses in witnesses.values():
                    self.exactly_one(uses, state)
                for h, uses in retained.items():
                    self.at_most(uses, 2 - crossings[h], state)
            self.exactly_one(states)

    def t_probes(self, t_options):
        for mark_text, options in t_options.items():
            mark = int(mark_text)
            states = []
            origin_rows = [(row, flag) for row, flag in self.rows if row & (1 << mark)]
            discarded = {}
            retained = {}
            for row, flag in origin_rows:
                d = self.pool.id(("discards", mark, row))
                r = self.pool.id(("retains", mark, row))
                discarded[row] = d
                retained[row] = r
                self.clauses += [[-d, flag], [-r, flag], [-r, -d], [-flag, d, r]]
            self.at_most(list(discarded.values()), 2)
            self.at_most(list(retained.values()), 4)
            for support in options:
                state = self.pool.id(("t", mark, support))
                states.append(state)
                omitted = ALL ^ (support | (1 << mark))
                crosses = [(h, (self.graph[h] & support).bit_count())
                           for h in vertex_ids(omitted)]
                saturated = mask(h for h, crossing in crosses if crossing >= 2)
                raw = 83 - (support & HIGH.WM).bit_count()
                known_excess = 5 + sum(max(0, crossing - 2) for _, crossing in crosses)
                available = raw - known_excess - 74
                costs = []
                for row, flag in self.rows:
                    selected = (row & support).bit_count()
                    if selected and row in discarded:
                        self.clauses.append([-state, -flag, discarded[row]])
                    for i in range(max(0, selected - 2)):
                        alias = self.pool.id(("low-excess", mark, support, row, i))
                        self.clauses.extend([[-flag, alias], [-alias, flag]])
                        costs.append(alias)
                    if row in retained:
                        for h in vertex_ids(row & saturated):
                            alias = self.pool.id(("high-excess", mark, support, row, h))
                            r = retained[row]
                            self.clauses.extend([[-r, alias], [-alias, r]])
                            costs.append(alias)
                self.at_most(costs, available, state)
            self.exactly_one(states)

    def solve(self, solver_name):
        with Solver(name=solver_name, bootstrap_with=self.clauses) as solver:
            return solver.solve()


def main(solver_name="cadical195"):
    rows = HIGH.replay()
    representatives = {}
    for row in rows:
        representatives.setdefault(canonical_key(row), row)
    representative_counts = Counter(key[0] for key in representatives)
    if representative_counts != {
        "P7+P1": 9,
        "P5+P3": 6,
        "C4+P3+P1": 9,
        "C6+P1+P1": 6,
    }:
        raise RuntimeError("Unexpected counts of canonical high graphs")
    print("representatives", dumps(representative_counts, sort_keys=True), flush=True)
    unsat = Counter()
    for index, row in enumerate(representatives.values()):
        graph = row["graph"]
        screen = RowScreen(graph, row["aprobes"])
        screen.incidence_bounds()
        screen.a_probes(row["aprobes"])
        screen.t_probes(row["tprobes"])
        if screen.solve(solver_name) is not False:
            raise RuntimeError(f"Unexcluded row formula {index + 1} ({row['shape']})")
        unsat[row["shape"]] += 1
    print("UNSAT", dumps(unsat, sort_keys=True), flush=True)


if __name__ == "__main__":
    main(*argv[1:])
