"""Replay the three possible width-eight maxima with three isolated highs."""

import argparse
import json

from Order67FourteenHighMaxTenFourIsolatesIncidence import (
    Choice, Formula, FULL, MAXIMUM, supported_domains,
)
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenThreeIsolates import ISOLATES, ROOT, terminal_options
from Order67FourteenHighSixXSevenUsedGradeTen import mask


MAXIMUM_HIGH = (0, 1, 2, 3)
OLD = (4, 5, 6, 7)
ENTRANTS = (8, 9)
ENTRANT_NEIGHBORHOODS = (
    ((2, 3), (2, 3)),
    ((1, 3), (2, 3)),
    ((0, 1), (2, 3)),
)
LOW_COUNTS = (7,) * 10 + (6,)
MAXIMUM_SUPPORT = mask((*MAXIMUM_HIGH, ROOT, *ISOLATES))
ROOT_SUPPORT = mask((*OLD, *ENTRANTS, *ISOLATES[:2]))
EXPECTED = {
    2: (166, 121165, 247744),
    1: (166, 109644, 222908),
    0: (168, 108297, 219680),
}


def high_graph(neighborhoods):
    """Fill the remaining degree at each of the four R in the maximum."""
    adj = [0] * len(LOW_COUNTS)

    def edge(v, w):
        adj[v] |= 1 << w
        adj[w] |= 1 << v

    for entrant, neighbors in zip(ENTRANTS, neighborhoods, strict=True):
        for neighbor in neighbors:
            edge(entrant, neighbor)
    remaining = tuple(v for v in MAXIMUM_HIGH for _ in range(2 - adj[v].bit_count()))
    for old, neighbor in zip(OLD, remaining, strict=True):
        edge(ROOT, old)
        edge(old, neighbor)
    return tuple(adj)


def replay(backend):
    for neighborhoods in ENTRANT_NEIGHBORHOODS:
        adj = high_graph(neighborhoods)
        shape = HighProjection(adj, 13, isolate_count=len(ISOLATES), upper_lows=LOW_COUNTS)
        sums = shape.sums(LOW_COUNTS)
        domains = {mark: tuple(Choice(*row) for row in terminal_options(shape, LOW_COUNTS, sums, mark))
                   for mark in range(len(LOW_COUNTS) + len(ISOLATES))}
        root = Choice(ROOT_SUPPORT, 0, 2, mask((*ENTRANTS, *ISOLATES[:2])))
        if root not in domains[ROOT]:
            raise ValueError(f'Missing required root profile: {neighborhoods}')
        domains[ROOT] = (root,)
        domains[MAXIMUM] = (Choice(MAXIMUM_SUPPORT, 0, 0, 0),)
        domains = supported_domains(domains, FULL)
        if not domains:
            raise ValueError(f'Unexpected empty high projection: {neighborhoods}')
        formula = Formula(adj, LOW_COUNTS, FULL, domains, isolate_count=len(ISOLATES))
        satisfiable = formula.solve(backend, pure_highs=True)
        common = len(set(neighborhoods[0]) & set(neighborhoods[1]))
        dimensions = len(formula.low_copies), formula.ids.top, len(formula.clauses)
        if dimensions != EXPECTED[common] or satisfiable:
            raise ValueError(f'Unexpected result for {neighborhoods}: {dimensions}, SAT={satisfiable}')
        print(json.dumps({
            'common_neighbors': common,
            'masks': dimensions[0],
            'variables': dimensions[1],
            'clauses': dimensions[2],
            'satisfiable': satisfiable,
        }), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver', choices=('cadical195', 'glucose42'))
    replay(parser.parse_args().solver)
