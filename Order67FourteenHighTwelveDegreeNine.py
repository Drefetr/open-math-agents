"""Replay the eight-, nine- and ten-mark incidence tests at maximum bare degree nine."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations, product

from pysat.solvers import Solver

from Order67FourteenHighMaxTenElevenEightSpokes import (
    HighProjection, basic_options, explicit_adjacency, possible_append, tight_domains,
)
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67FourteenHighThirteenDegreeNineManyEight import compositions, support_rows
from Order67FourteenHighTwelveEightSpokeIncidence import incidence_formula
from Order67TerminalScreen import vertices


# Geometries, narrowed geometries, exact labels tested, local labels, coverage labels, isolated labels.
EXPECTED = {
    8: (33175, 282, 1088000, 1024, 165, 0),
    9: (8400, 79, 77312, 152, 43, 2),
    10: (2050, 25, 6208, 34, 23, 0),
}
EIGHT_MARK_SURVIVOR = ((6, 9, 17, 34, 36, 24), (0,) * 6, 4, 0, (7,) * 6)


def geometries(marks=10):
    outside = 14 - marks
    for graph in triangle_free_atlas(outside):
        automorphisms = tuple(
            p for p in permutations(range(outside))
            if all(sum(1 << p[u] for u in vertices(graph[v])) == graph[p[v]] for v in range(outside))
        )
        for isolated in (0, 1):
            leaves = marks - isolated
            for pairs in range(leaves // 2 + 1):
                for attached in compositions(leaves - 2 * pairs, outside):
                    if any(tuple(attached[i] for i in p) < attached for p in automorphisms):
                        continue
                    degrees = tuple(d + row.bit_count() for d, row in zip(attached, graph, strict=True))
                    if max(degrees) <= 9:
                        yield graph, attached, pairs, isolated, degrees


def upper_leaf_gate(record, caps):
    graph, attached, pairs, isolated, degrees = record
    neighbors = tuple(set(vertices(row)) for row in graph)
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    pending = {i for i, count in enumerate(attached) if count}
    if pairs:
        pending.add(-1)
    for chosen, t, grade, shortage, excess, mates, joined in support_rows(
        neighbors, attached, pairs, isolated,
    ):
        if t != 7 or grade + sum(grades[i] for i in chosen) < 63 + excess:
            continue
        # The shortage here counts the mark's own one-unit shortage before centering.
        if shortage + sum(8 - caps[i] for i in chosen) > 7:
            continue
        pending.difference_update(mates)
        if joined:
            pending.discard(-1)
        if not pending:
            return True
    return False


def rank_batch(batch):
    counts, labels = Counter(), set()
    for record in batch:
        graph, attached, pairs, isolated, degrees = record
        counts['geometries'] += 1
        caps = tuple(min(7, 9 - h) for h in degrees)
        if not upper_leaf_gate(record, caps):
            continue
        counts['upper leaf gate'] += 1
        outside = len(graph)
        adj = explicit_adjacency(graph, attached, pairs)
        marks = (8,) * (len(adj) - outside)
        domains = tuple(tuple(range(max(0, 6 - h), cap + 1))
                        for h, cap in zip(degrees, caps, strict=True))
        shape = HighProjection(adj, 12, isolate_count=isolated, upper_lows=caps + marks)
        first_leaves = tuple(outside + sum(attached[:i]) for i, d in enumerate(attached) if d)
        if pairs:
            first_leaves += (len(adj) - 2 * pairs,)
        narrowed = tight_domains(shape, domains, marks, first_leaves)
        if narrowed:
            counts['narrowed'] += 1
            for label in product(*narrowed):
                counts['exact labels tested'] += 1
                sums = shape.sums(label + marks)
                if basic_options(shape, sums, first_leaves) < 3:
                    continue
                if any(h + c > 6 and not shape.possible(shape.patterns(i, c), sums)
                       for i, (h, c) in enumerate(zip(degrees, label, strict=True))):
                    continue
                labels.add((graph, attached, pairs, isolated, label))
        HighProjection.patterns.cache_clear()
    return counts, labels


def passes_coverage(record):
    return overlap_search(record, independence=12, coverage=True)[0]


def ordinary_extensions(record):
    graph, attached, pairs, isolated, lows = record
    bare = explicit_adjacency(graph, attached, pairs) + (0,) * isolated
    lows += (8,) * (14 - len(lows))
    shape = HighProjection(bare, 12, isolate_count=0, upper_lows=lows)
    outside = (*range(len(graph)), *range(14 - isolated, 14))
    low_good = {i for i in outside if lows[i] == 8 or not possible_append(shape, i, lows)}
    high_good = {i for i in outside if not possible_append(shape, i, lows, high=True)}
    HighProjection.patterns.cache_clear()
    candidates = tuple((i, j) for i, j in combinations(outside, 2)
                       if not bare[i] & (1 << j) and i not in high_good and j not in high_good)
    bare_edges = tuple((i, j) for i, row in enumerate(bare) for j in vertices(row) if i < j)
    fours = tuple(tuple(combinations(group, 2)) for group in combinations(outside, 4))
    for subset in range(1 << len(candidates)):
        ordinary = list(bare)
        chosen = tuple(candidates[bit] for bit in vertices(subset))
        for i, j in chosen:
            ordinary[i] |= 1 << j
            ordinary[j] |= 1 << i
        if any((i in low_good or j in low_good) and not ordinary[i] & ordinary[j] for i, j in chosen):
            continue
        if any(ordinary[i] & ordinary[j] for i, j in bare_edges):
            continue
        if any(all(ordinary[i] & (1 << j) for i, j in edges) for edges in fours):
            continue
        yield tuple(ordinary)


def collect_rank_cases(marks, evaluate):
    counts, labels = Counter(), set()
    for local_counts, local_labels in evaluate(rank_batch, chunks(geometries(marks), 48)):
        counts.update(local_counts)
        labels.update(local_labels)
    ranked = sorted(labels)
    survivors = tuple(record for record, passed in
                      zip(ranked, evaluate(passes_coverage, ranked), strict=True) if passed)
    return counts, len(labels), survivors


def replay_ranks(workers, marks=10):
    if workers == 1:
        counts, local_count, survivors = collect_rank_cases(marks, map)
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            counts, local_count, survivors = collect_rank_cases(marks, pool.map)
    print('Rank census:', dict(counts), 'local:', local_count, 'coverage:', len(survivors), flush=True)
    census = (counts['geometries'], counts['narrowed'], counts['exact labels tested'],
              local_count, len(survivors), sum(record[3] for record in survivors))
    if census != EXPECTED[marks]:
        raise ValueError(f'Unexpected {marks}-mark rank census: {census}')
    for record in survivors:
        graph, attached, pairs, isolated, _ = record
        bare = explicit_adjacency(graph, attached, pairs) + (0,) * isolated
        possible = tuple(ordinary for ordinary in ordinary_extensions(record)
                         if overlap_search(record, independence=12, coverage=True, ordinary_adj=ordinary)[0])
        if possible != (bare,):
            raise ValueError(f'Unexpected ordinary extensions for {record}: {possible}')
    return survivors


def refute(index, record, backend, *, expect_projection=False):
    with Solver(name=backend) as solver:
        native_at_most = solver.add_atmost if backend == 'minicard' else None
        clauses, variables, choices, masks = incidence_formula(record, native_at_most=native_at_most)
        print(f'Case {index} variables, clauses, rows, masks:',
              variables, len(clauses), choices, masks, flush=True)
        solver.append_formula(clauses)
        clauses.clear()
        feasible = solver.solve()
        if feasible != expect_projection:
            raise ValueError(f'{backend} gave unexpected incidence feasibility for case {index}: {record}, {feasible}')
    print(f'Case {index}: {backend} {"SAT" if feasible else "UNSAT"}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver', nargs='?', choices=('cadical195', 'glucose42', 'minicard'), default='glucose42')
    parser.add_argument('--marks', type=int, choices=EXPECTED, default=10)
    parser.add_argument('--case', type=int)
    parser.add_argument('--workers', type=int, choices=range(1, 5), default=2)
    parser.add_argument('--ranks-only', action='store_true')
    args = parser.parse_args()
    if args.case is not None and not 1 <= args.case <= EXPECTED[args.marks][4]:
        parser.error(f'case must be between 1 and {EXPECTED[args.marks][4]}')
    survivors = replay_ranks(args.workers, args.marks)
    if args.marks == 8 and survivors[128] != EIGHT_MARK_SURVIVOR:
        raise ValueError('Unexpected index for the eight-mark cycle projection')
    if args.ranks_only:
        return
    for index, record in enumerate(survivors, 1):
        if args.case is None or args.case == index:
            refute(index, record, args.solver, expect_projection=args.marks == 8 and index == 129)


if __name__ == '__main__':
    main()
