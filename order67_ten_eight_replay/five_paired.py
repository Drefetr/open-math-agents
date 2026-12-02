"""Replay the one-pair case among five eight-spoke leaves."""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from projection import (
    bits, has_high_family, has_low_cover, known_good, maximum_options,
    necessary_options, support_parameters,
)


W = tuple(range(9))
CHOSEN = W[:4]
OMITTED = W[4:]
ROLES = (1, 0, 0, 0, 1, 1, 0, 0, 0)
LEAVES = bits(range(9, 14))
W_MASK = bits(W)


EXPECTED_COUNTS = {
    12: {
        'cuts': 26, 'high graphs': 464, 'untyped local': 10, 'grade patterns': 8,
        'typed joint': 10, 'exact joint': 10, 'covered': 0,
    },
    13: {
        'cuts': 26, 'high graphs': 464, 'untyped local': 10, 'grade patterns': 8,
        'typed joint': 0, 'exact joint': 0, 'covered': 0,
    },
}


def cut_degrees():
    selected = (1, 2, 2, 2)
    omitted = (1, 1, 2, 2, 2)
    for j in (0, 2):
        # The omitted mates are symmetric, as are the omitted nonmates.
        yield selected, tuple(degree - (i == j) for i, degree in enumerate(omitted))
    for j in (0, 1):
        # A grade-nine selected vertex of high degree three is unique.
        yield tuple(degree + (i == j) for i, degree in enumerate(selected)), omitted


def cut_edges(left, right):
    def visit(index, remaining):
        if index == len(CHOSEN):
            assert not any(remaining)
            yield ()
            return
        remaining_rows = len(CHOSEN) - index - 1
        must = tuple(j for j, count in enumerate(remaining) if count > remaining_rows)
        optional = tuple(j for j, count in enumerate(remaining) if 0 < count <= remaining_rows)
        if len(must) > left[index]:
            return
        for other in combinations(optional, left[index] - len(must)):
            neighbors = (*must, *other)
            rest = tuple(count - (j in neighbors) for j, count in enumerate(remaining))
            edges = tuple((CHOSEN[index], OMITTED[j]) for j in neighbors)
            for suffix in visit(index + 1, rest):
                yield edges + suffix

    yield from visit(0, right)


def adjacency(edges):
    adj = [0] * len(W)
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def rooted_graphs(counts):
    seen_cut = set()
    seen_graph = set()
    cut_labels = (1, 2, 2, 2, 3, 3, 4, 4, 4)
    for left, right in cut_degrees():
        for crossing in cut_edges(left, right):
            base = adjacency(crossing)
            key = canonical(base, labels=cut_labels)
            if key in seen_cut:
                continue
            seen_cut.add(key)
            counts['cuts'] += 1
            eligible = tuple((u, v) for u, v in combinations(OMITTED, 2) if not base[u] & base[v])
            for chosen in product((False, True), repeat=len(eligible)):
                added = tuple(edge for edge, include in zip(eligible, chosen, strict=True) if include)
                adj = adjacency(crossing + added)
                if any(not 1 <= adj[v].bit_count() <= 2 for v in (0, 4, 5)):
                    continue
                if any(adj[u] & adj[v] for u, v in added):
                    continue
                key = canonical(adj, labels=ROLES)
                if key not in seen_graph:
                    seen_graph.add(key)
                    counts['high graphs'] += 1
                    yield key


def case_with_labels(adj, roles, labels):
    edges = tuple((u, v) for u, v in combinations(W, 2) if adj[u] & (1 << v))
    return edges, roles, 1, 0, labels


def joint_with_maximum(domains, good, maxima):
    for support, slack in maxima:
        restricted = {
            v: tuple(row for row in rows if not support & (1 << v)
                     or (support & row[0] & good).bit_count() <= 3 + slack)
            for v, rows in domains.items()
        }
        if has_high_family(restricted, good):
            return True
    return False


def surviving_cases(alpha, counts):
    for adj, roles in rooted_graphs(counts):
        h = tuple(adj[v].bit_count() + roles[v] for v in W)
        upper = tuple(min(7, 9 - degree) for degree in h)
        neigh, c, domains = necessary_options(case_with_labels(adj, roles, upper), orders=(12,))
        if not all(domains.values()):
            continue
        counts['untyped local'] += 1
        nine_eligible = tuple(v for v in W if h[v] + upper[v] == 9 and not roles[v])
        mate_mask = bits(v for v in W if roles[v])
        low_good = LEAVES | bits(v for v in W if h[v] in (2, 3))
        seen_patterns = set()
        seen_exact = set()
        for selected in product((False, True), repeat=len(nine_eligible)):
            nine = mate_mask | bits(v for v, exact in zip(nine_eligible, selected, strict=True) if exact)
            pattern = canonical(adj, labels=tuple((roles[v], nine >> v & 1) for v in W))
            if pattern in seen_patterns:
                continue
            seen_patterns.add(pattern)
            missing = W_MASK ^ nine
            rows = {v: tuple(row for row in choices if not row[0] & missing) for v, choices in domains.items()}
            good = low_good & (LEAVES | nine)
            if not has_high_family(rows, good):
                continue
            counts['grade patterns'] += 1
            limits = tuple((9 - h[v],) if nine & (1 << v) else
                           range(max(0, 6 - h[v]), min(7, 8 - h[v]) + 1) for v in W)
            for exact in product(*limits):
                key, colors = canonical(adj, labels=tuple(zip(roles, exact, strict=True)))
                if (key, colors) in seen_exact:
                    continue
                seen_exact.add((key, colors))
                all_counts = (*exact, *c[len(W):])
                parameters = tuple(support_parameters(neigh, all_counts, sizes=range(alpha + 1)))
                maxima = tuple(maximum_options(parameters, alpha))
                if not joint_with_maximum(rows, good, maxima):
                    continue
                counts['typed joint'] += 1
                case = case_with_labels(adj, roles, exact)
                exact_neigh, exact_counts, exact_rows = necessary_options(case, orders=(12,))
                if (exact_neigh != neigh or exact_counts != all_counts or
                        {v: tuple(choices) for v, choices in exact_rows.items()} != rows):
                    raise ValueError(f'Inconsistent typed terminal domains for {case}')
                certified = known_good(neigh, all_counts, parameters, rows, high=False,
                                       maximum_order=alpha)
                exact_good = good | certified
                if not joint_with_maximum(rows, exact_good, maxima):
                    continue
                counts['exact joint'] += 1
                if has_low_cover(case, orders=(12,), maximum_order=alpha):
                    counts['covered'] += 1
                    yield case


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alpha', type=int, choices=(12, 13))
    args = parser.parse_args()
    counts = Counter()
    residues = tuple(surviving_cases(args.alpha, counts))
    actual = {stage: counts[stage] for stage in EXPECTED_COUNTS[args.alpha]}
    if residues or actual != EXPECTED_COUNTS[args.alpha]:
        raise ValueError(f'Unexpected replay results at {args.alpha}: {actual}, {residues}')
    print(actual)


if __name__ == '__main__':
    main()
