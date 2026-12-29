"""Exact two-block cover for small instances. Python 3.10+, no solver.

Graphs are adjacency dictionaries with sets of neighbours. The two blocks
use separate local names. Rows are dictionaries of sets of exterior labels.
"""
from itertools import combinations, product


def independent(graph, subset):
    return all(graph[x].isdisjoint(subset) for x in subset)


def triangle_free(graph):
    return all(x not in row and all(x in graph[y] for y in row)
               and independent(graph, row) for x, row in graph.items())


def subsets(items):
    items = list(items)
    for length in range(len(items) + 1):
        for subset in combinations(items, length):
            yield frozenset(subset)


def independent_sets(graph):
    return [s for s in subsets(graph) if independent(graph, s)]


def project(local_rows, exterior):
    return ({x: row & exterior for x, row in local_rows.items()},
            {x: row - exterior for x, row in local_rows.items()})


def choices(left, right, rows, other):
    legal = [(x, y) for x, y in product(left, right) if not rows[x] & other[y]]
    conflicts = {e: set() for e in legal}
    for (x, y), (u, v) in combinations(legal, 2):
        if (x == u and v in right[y]) or (y == v and u in left[x]):
            conflicts[x, y].add((u, v))
            conflicts[u, v].add((x, y))
    return conflicts


def clauses(left, right, rows, other, traces, cap, legal):
    """Use ALL independent traces, or a stated subfamily for lower bounds."""
    masks = independent_sets(left), independent_sets(right)
    demands = set()
    for trace in traces:
        size = cap + 1 - len(trace)
        if size <= 0:
            return [frozenset()]
        avail = [{x for x, row in table.items() if not row & trace}
                 for table in (rows, other)]
        for a, b in product(*masks):
            if len(a) + len(b) == size and a <= avail[0] and b <= avail[1]:
                demands.add(frozenset(e for e in product(a, b) if e in legal))
    minimal = []
    for demand in sorted(demands, key=len):
        if not any(previous <= demand for previous in minimal):
            minimal.append(demand)
    return minimal


def cover(conflicts, demands, budget=None):
    """A conflict-free hitting set or None. Branch on a shortest residual clause."""
    if budget is None:
        budget = len(conflicts)

    def visit(remaining, forbidden, selected):
        if not remaining:
            return selected
        if len(selected) == budget:
            return None
        branch = min((d - forbidden for d in remaining), key=len)
        for e in branch:
            answer = visit([d for d in remaining if e not in d],
                           forbidden | conflicts[e], selected | {e})
            if answer is not None:
                return answer
        return None

    return visit(demands, set(), set())


def solve(exterior, left, right, rows, other, cap, budget=None):
    """Exponential exact test for a fixed pair of legal blocks and projected rows."""
    assert triangle_free(exterior)
    for graph, table in ((left, rows), (right, other)):
        assert triangle_free(graph) and graph.keys() == table.keys()
        assert all(r <= exterior.keys() and independent(exterior, r) for r in table.values())
        assert all(not table[x] & table[y] for x in graph for y in graph[x])
    conflicts = choices(left, right, rows, other)
    demands = clauses(left, right, rows, other, independent_sets(exterior),
                      cap, conflicts)
    return cover(conflicts, demands, budget)
