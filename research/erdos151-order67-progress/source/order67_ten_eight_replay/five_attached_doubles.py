"""Replay five attached leaves with one or two double mates."""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from five_paired import CHOSEN, LEAVES, OMITTED, W, W_MASK, adjacency, cut_edges, joint_with_maximum
from projection import (
    bits, has_high_family, has_low_cover, known_good, maximum_options,
    necessary_options, support_parameters,
)


ROLES = {1: (2, 0, 0, 0, 1, 1, 1, 0, 0), 2: (2, 0, 0, 0, 2, 1, 0, 0, 0)}


EXPECTED_COUNTS = {
    (12, 1): {
        'cuts': 12, 'high graphs': 502, 'untyped local': 71, 'grade patterns': 37,
        'typed joint': 67, 'exact joint': 67, 'covered': 0,
    },
    (12, 2): {
        'cuts': 8, 'high graphs': 191, 'untyped local': 38, 'grade patterns': 7,
        'typed joint': 9, 'exact joint': 9, 'covered': 0,
    },
    (13, 1): {
        'cuts': 12, 'high graphs': 502, 'untyped local': 71, 'grade patterns': 37,
        'typed joint': 14, 'exact joint': 14, 'covered': 0,
    },
    (13, 2): {
        'cuts': 8, 'high graphs': 191, 'untyped local': 38, 'grade patterns': 21,
        'typed joint': 71, 'exact joint': 2, 'covered': 0,
    },
}


def cut_degrees(doubles):
    selected = (0, 2, 2, 2)
    omitted = (1, 1, 1, 2, 2) if doubles == 1 else (0, 1, 2, 2, 2)
    for j in ((0, 3) if doubles == 1 else (1, 2)):
        yield selected, tuple(degree - (i == j) for i, degree in enumerate(omitted))
    for j in (0, 1):
        yield tuple(degree + (i == j) for i, degree in enumerate(selected)), omitted


def rooted_graphs(doubles, counts):
    seen_cut = set()
    seen_graph = set()
    roles = ROLES[doubles]
    cut_labels = tuple((v in CHOSEN, roles[v]) for v in W)
    for left, right in cut_degrees(doubles):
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
                if any(adj[v].bit_count() > 1 for v in W if roles[v] == 2):
                    continue
                if any(not 1 <= adj[v].bit_count() <= 4 for v in W if roles[v] == 1):
                    continue
                if any(adj[u] & adj[v] for u, v in added):
                    continue
                key = canonical(adj, labels=roles)
                if key not in seen_graph:
                    seen_graph.add(key)
                    counts['high graphs'] += 1
                    yield key


def case_with_labels(adj, roles, labels):
    edges = tuple((u, v) for u, v in combinations(W, 2) if adj[u] & (1 << v))
    return edges, roles, 0, 0, labels


def surviving_cases(alpha, doubles, counts):
    for adj, roles in rooted_graphs(doubles, counts):
        h = tuple(adj[v].bit_count() + roles[v] for v in W)
        upper = tuple(min(7, 9 - degree) for degree in h)
        neigh, c, domains = necessary_options(case_with_labels(adj, roles, upper), orders=(12,))
        if not all(domains.values()):
            continue
        counts['untyped local'] += 1
        nine_eligible = tuple(v for v in W if h[v] + upper[v] == 9 and not roles[v])
        mate_mask = bits(v for v in W if roles[v])
        # At alpha 13 an extra-low append from a grade-nine h=3 high could
        # only reach a maximum choosing all five leaves and retaining its
        # old high neighbors. That maximum cannot choose a mate.
        low_good = LEAVES | bits(v for v in W if h[v] == 2 or (
            h[v] == 3 and (alpha == 12 or adj[v] & mate_mask)
        ))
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
    parser.add_argument('doubles', type=int, choices=(1, 2))
    args = parser.parse_args()
    counts = Counter()
    residues = tuple(surviving_cases(args.alpha, args.doubles, counts))
    expected = EXPECTED_COUNTS[args.alpha, args.doubles]
    actual = {stage: counts[stage] for stage in expected}
    if residues or actual != expected:
        raise ValueError(f'Unexpected replay results at {args.alpha}, d={args.doubles}: {actual}, {residues}')
    print(actual)


if __name__ == '__main__':
    main()
