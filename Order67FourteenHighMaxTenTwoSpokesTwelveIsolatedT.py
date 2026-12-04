"""Rooted T census at two isolated eight-spoke highs and alpha twelve."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json

from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import vertices

ROOT = 5
W = (1 << 12) - 1
MARKS = (1 << 12) | (1 << 13)
ROOT_SUPPORT = 31 | MARKS
MARK_LOWS = (8, 8)
ISOLATES = (12, 13)
T, D, R, P = (10, 7), (10, 6), (9, 7), (9, 6)
CASES = (
    ((T, T, T, T, R), ((1, 2, 2, 2, 2, 2),)),
    ((T, T, T, D, R), ((2, 2, 2, 2, 2, 2),)),
    ((T, T, T, T, P), ((2, 2, 2, 2, 2, 2),)),
    ((T, T, T, T, T), ((2, 2, 2, 2, 2, 2), (1, 2, 2, 2, 2, 3))),
    ((T, T, T, T, D), ((2, 2, 2, 2, 2, 3),)),
)
EXPECTED = (
    {'labeled cuts': 50940, 'cuts': 38, 'completed': 6076, 'prunes': 3213, 'optimistic': 3},
    {'labeled cuts': 73080, 'cuts': 44, 'completed': 2961, 'prunes': 1255, 'optimistic': 2},
    {'labeled cuts': 111000, 'cuts': 20, 'completed': 1689, 'prunes': 780, 'optimistic': 3},
    {'labeled cuts': 172140, 'cuts': 45, 'completed': 3212, 'prunes': 2233,
     'optimistic': 6, 'refined': 2, 'local': 2},
    {'labeled cuts': 94440, 'cuts': 67, 'completed': 2088, 'prunes': 1267,
     'optimistic': 6, 'refined': 1, 'local': 1},
)
EXPECTED_AUDITS = (25, 12, 7, 13, 9)


def label_tables(types):
    groups = defaultdict(list)
    for i, kind in enumerate(types):
        groups[kind].append(i)
    tables = []
    for images in product(*(permutations(group) for group in groups.values())):
        perm = list(range(5))
        for source, target in zip(groups.values(), images, strict=True):
            for i, j in zip(source, target, strict=True):
                perm[i] = j
        tables.append(tuple(sum(1 << perm[i] for i in vertices(bits)) for bits in range(32)))
    return tuple(tables)


@cache
def five_supports(source):
    return tuple(sum(1 << i for i in chosen)
                 for chosen in combinations((i for i in range(12) if i != source), 5))


def available(cut, pinned):
    return tuple((x, tuple(s for s in five_supports(x) if not cut[x] & ~s
                           and all(not cut[v] & s for v in vertices(s)))) for x in pinned)


def complete(cut, fixed, domains, counts):
    graph = list(cut)
    edges = tuple((u, v) for u, v in combinations(range(ROOT + 1, 12), 2)
                  if not cut[u] & cut[v])
    old = tuple(tuple(vertices(cut[x])) for x, _ in domains)

    def visit(start):
        caps = fixed + tuple(min(7, 10 - row.bit_count()) for row in graph[ROOT + 1:])
        if min(caps) < 0 or any(sum(7 - caps[v] for v in required) > 1 for required in old):
            counts['prunes'] += 1
            return
        yield tuple(graph), caps
        for index in range(start, len(edges)):
            u, v = edges[index]
            if graph[u] & graph[v]:
                continue
            graph[u] |= 1 << v
            graph[v] |= 1 << u
            yield from visit(index + 1)
            graph[u] ^= 1 << v
            graph[v] ^= 1 << u

    yield from visit(0)


def gate(graph, caps, domains):
    degrees = tuple(row.bit_count() for row in graph)
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    for source, supports in domains:
        for support in supports:
            chosen = tuple(vertices(support))
            if any(graph[v] & support for v in chosen):
                continue
            deficit = sum(7 - caps[v] for v in chosen)
            if deficit > 1:
                continue
            cut = tuple((graph[v] & support).bit_count()
                        for v in vertices(W & ~(support | (1 << source))))
            shortage = sum(max(0, 2 - n) for n in cut)
            excess = sum(max(0, n - 2) for n in cut)
            if deficit + shortage <= 1 and sum(grades[v] for v in chosen) >= 49 + excess:
                break
        else:
            return False
    return True


def allowed(i, h, c, order, support):
    if i == ROOT:
        return order == 12 and support == ROOT_SUPPORT
    if i >= 0 and (h, c) == (3, 7):
        return order == 12 and support.bit_count() == 7 and support & MARKS == MARKS
    return True


class Projection(HighProjection):
    @cache
    def patterns(self, i, c):
        rows = super().patterns(i, c)
        if i is None or i < 0:
            return rows
        return tuple(row for row in rows if allowed(i, self.degrees[i], c, row.n, row.support))


def refine(graph, caps, counts):
    degrees = tuple(row.bit_count() for row in graph)
    shape = Projection((*graph, 0, 0), 12, isolate_count=0, upper_lows=(*caps, *MARK_LOWS))
    ranges = tuple((c,) if i <= ROOT else tuple(range(max(0, 6 - h), c + 1))
                   for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
    try:
        domains = tight_domains(shape, ranges, MARK_LOWS, ISOLATES)
        if not domains:
            return
        counts['refined'] += 1
        for label in supported_labels(shape, degrees, domains, ISOLATES):
            counts['local'] += 1
            record = graph, (0,) * len(graph), 0, 2, label
            lows = (*label, *MARK_LOWS)

            def row_filter(i, row):
                return allowed(i, shape.degrees[i], lows[i], row.order, row.support)

            args = dict(independence=12, row_filter=row_filter, low_good_types=(R, D, T))
            joint, _, stats = overlap_search(record, **args)
            print(json.dumps(dict(graph=graph, label=label, joint=joint, stats=stats)), flush=True)
            if joint:
                counts['joint'] += 1
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def audit_gate(graph, caps, domains, direct):
    shape = Projection((*graph, 0, 0), 12, isolate_count=0, upper_lows=(*caps, *MARK_LOWS))
    try:
        sums = shape.sums((*caps, *MARK_LOWS))
        passes = all(shape.possible(
            tuple(row for row in HighProjection.patterns(shape, x, 7)
                  if row.n == 12 and row.support.bit_count() == 7 and row.support & MARKS == MARKS),
            sums,
        ) for x, _ in domains)
        if passes != direct:
            raise ValueError(f'T gate mismatch: {graph}, {caps}')
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def replay(audit):
    for index, (types, columns) in enumerate(CASES):
        counts = Counter()
        pinned = (*tuple(i for i, kind in enumerate(types) if kind == T), ROOT)
        fixed = (*tuple(c for _, c in types), 7)
        rows = tuple(b - c for b, c in types)
        colors = (*tuple((1, *kind) for kind in types), (2, 10, 7), *((0, 0, 0),) * 6)
        tables = label_tables(types)
        cuts, graphs = set(), set()
        for margin in columns:
            for cut in bipartite_cuts(rows, (3, *margin)):
                counts['labeled cuts'] += 1
                key = (cut[ROOT], cut[ROOT + 1:])
                key = min((table[key[0]], tuple(sorted(table[col] for col in key[1])))
                          for table in tables)
                if key in cuts:
                    continue
                cuts.add(key)
                counts['cuts'] += 1
                domains = available(cut, pinned)
                if any(not supports for _, supports in domains):
                    counts['empty cut'] += 1
                    continue
                for graph, caps in complete(cut, fixed, domains, counts):
                    counts['completed'] += 1
                    passed = gate(graph, caps, domains)
                    if audit and counts['completed'] % 251 == 1:
                        audit_gate(graph, caps, domains, passed)
                        counts['audited'] += 1
                    if not passed:
                        continue
                    key = canonical(graph, labels=colors)
                    if key not in graphs:
                        graphs.add(key)
                        counts['optimistic'] += 1
                        refine(graph, caps, counts)
        audited = counts.pop('audited', 0)
        if counts != EXPECTED[index] or audited != (EXPECTED_AUDITS[index] if audit else 0):
            raise ValueError(f'Unexpected census in profile {index}: {counts}, {audited} audits')
        report = dict(profile=index, types=types, counts=counts)
        print(json.dumps(report), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true')
    replay(parser.parse_args().audit)
