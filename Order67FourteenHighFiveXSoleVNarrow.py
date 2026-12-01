"""Replay sole-V terminals without a broad support and with a two-X support."""

import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from math import prod

from Order67FourteenHighFourXNoY import completions
from Order67FourteenHighFiveXSoleV import (
    COLUMN_PAIRS, V_BIT, X, X_MASK, equal_columns, mask_of,
    subtract_column, support_options,
)
from Order67TerminalScreen import Projection, SIZE, vertices


SELECTED = (1, 2, 5, 6, 7, 8)
SELECTED_MASK = mask_of(SELECTED)
OMITTED = (0, 3, 4, 9, 10, 11, 12, 13)
ROW_DEGREES = (2, 2, 1, 3, 3, 5)
LOW_DEGREES = {3: 7, 4: 6, 5: 6, 6: 5}
COUNTERS = ("cuts", "completions", "individual_terminals", "compatible_lists",
            "lists_with_row_matching", "distinct_lists", "terminal", "incidence", "cover")
EXPECTED = {
    0: (4412, 131946, 281, 663, 432, 216, 112406, 94, 0),
    1: (4090, 92430, 480, 900, 884, 444, 260364, 136, 0),
    2: (334, 5157, 122, 176, 176, 88, 52442, 58, 0),
}


def normalized_cuts(old_x):
    for mark in COLUMN_PAIRS:
        if (mark & 3).bit_count() != old_x:
            continue
        after_mark = subtract_column(ROW_DEGREES, mark)
        for at, first in enumerate(COLUMN_PAIRS):
            after_first = subtract_column(after_mark, first)
            for second in COLUMN_PAIRS[at:]:
                remaining = subtract_column(after_first, second)
                yield from equal_columns(remaining, 0, 5, (mark, first, second))


def bare_completions(columns):
    adjacency = [0] * SIZE
    for v, col in zip(OMITTED, columns):
        adjacency[v] = mask_of(SELECTED[i] for i in vertices(col))
        for u in vertices(adjacency[v]):
            adjacency[u] |= 1 << v
    # Only vertices from 9 on may have more high neighbors than appear in
    # the fixed two-X cut. The shared completion only uses this prefix length.
    yield from completions(adjacency, SELECTED + OMITTED[:3])


def discarded_pairs(mark, entrants, bare_low_types):
    first, *others = vertices(entrants)
    for partner in others:
        left = mask_of((first, partner)) & bare_low_types
        right = mask_of(v for v in others if v != partner) & bare_low_types
        yield ((1 << mark) | left, (1 << mark) | right)


def fits_support(row, support):
    return (row & support).bit_count() <= 2


def compatible_rows(adjacency, supports, bare_low_types, first_pair):
    @cache
    def allowed(row):
        return (row.bit_count() <= 5
                and all(fits_support(row, support) for support in supports)
                and all(not adjacency[v] & row for v in vertices(row)))

    options = [(first_pair,)]
    for mark, support in enumerate(supports[1:], start=1):
        possible = tuple(pair for pair in discarded_pairs(mark, support & ~adjacency[mark], bare_low_types)
                         if all(allowed(row) for row in pair))
        if not possible:
            return False
        options.append(possible)

    def combine(rows):
        for index, (contacts, marks) in enumerate(rows):
            if not allowed(contacts):
                return False
            for mark in vertices(contacts & X_MASK & ~marks):
                if not contacts & supports[mark]:
                    continue
                # A forced bare neighbor seen by this terminal cannot have
                # been retained. It fills one of the mark's two discard slots.
                for target, (other_contacts, other_marks) in enumerate(rows):
                    if target == index or not other_marks & (1 << mark) or other_marks & marks:
                        continue
                    joined = list(rows)
                    joined[target] = (contacts | other_contacts, marks | other_marks)
                    del joined[index]
                    if combine(tuple(joined)):
                        return True
                return False
        return True

    return any(combine(tuple((row, 1 << mark) for mark, pair in enumerate(choice) for row in pair))
               for choice in product(*options))


def support_lists(adjacency, counts):
    high_degrees = tuple(neighbors.bit_count() for neighbors in adjacency)
    allowed = X_MASK | V_BIT | mask_of(v for v in range(6, SIZE) if high_degrees[v] in LOW_DEGREES)
    bare_low_types = X_MASK | V_BIT | mask_of(v for v in range(6, SIZE) if high_degrees[v] in (3, 5))
    choices = []
    for mark in X[1:]:
        options = tuple(support for support in support_options(adjacency, high_degrees, allowed, mark)
                        if support & V_BIT)
        if not options:
            return
        choices.append(options)
    counts["individual_terminals"] += 1

    seen = set()
    for first_pair in discarded_pairs(0, SELECTED_MASK & ~adjacency[0], bare_low_types):
        filtered = [tuple(support for support in options if all(fits_support(row, support) for row in first_pair))
                    for options in choices]
        for tail in product(*filtered):
            supports = (SELECTED_MASK, *tail)
            counts["compatible_lists"] += 1
            if not compatible_rows(adjacency, supports, bare_low_types, first_pair):
                continue
            counts["lists_with_row_matching"] += 1
            if supports in seen:
                continue
            seen.add(supports)
            counts["distinct_lists"] += 1
            appearing = 0
            for support in supports:
                appearing |= support
            fixed = (8,) * 6 + tuple(LOW_DEGREES[high_degrees[v]] if appearing & (1 << v) else -1
                                     for v in range(6, SIZE))
            yield supports, fixed


def possible_labels(projection):
    # Fix the mark's exact label and raise only other undecided labels.
    # This increases available grade and decreases deficit on every support.
    domains = tuple(projection.domains)
    while all(domains):
        labels = [max(domain) for domain in domains]
        updated = []
        for mark, domain in enumerate(domains):
            kept = []
            highest = labels[mark]
            for c in domain:
                if projection.h[mark] + c < 7:
                    kept.append(c)
                    continue
                labels[mark] = c
                b, grades, deficits = projection._support_values(labels)
                options = projection._terminal_options(mark, b, labels, grades, deficits)
                if next(options, None) is not None:
                    kept.append(c)
            labels[mark] = highest
            if not kept:
                return ()
            updated.append(tuple(kept))
        updated = tuple(updated)
        if updated == domains:
            return domains
        domains = updated
    return ()


def replay(old_x):
    counts = Counter(dict.fromkeys(COUNTERS, 0))
    for cut in normalized_cuts(old_x):
        counts["cuts"] += 1
        for adjacency in bare_completions(cut):
            counts["completions"] += 1
            for supports, fixed in support_lists(adjacency, counts):
                projection = Projection(adjacency, fixed, supports)
                domains = possible_labels(projection)
                counts["terminal"] += prod(map(len, projection.domains)) - (prod(map(len, domains)) if domains else 0)
                if not domains:
                    continue
                for labels in product(*domains):
                    result, bound = projection.classify(labels, foreign_cover=True)
                    if result == "survives":
                        raise SystemExit(f"Surviving labeled projection: {adjacency}, {labels}, {supports}, {bound}")
                    counts[result] += 1
    observed = tuple(counts[key] for key in COUNTERS)
    if observed != EXPECTED[old_x]:
        raise SystemExit(f"Unexpected counts for {old_x} old X: {observed}")
    return dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--old-x", type=int, choices=range(3), action="append",
                        help="Replay only this number of old X; repeat to select several")
    args = parser.parse_args()
    for old_x in args.old_x if args.old_x is not None else range(3):
        print(json.dumps({"old_x": old_x, **replay(old_x)}), flush=True)


if __name__ == "__main__":
    main()
