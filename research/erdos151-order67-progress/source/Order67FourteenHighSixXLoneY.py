"""Exclude the lone Y with six X and no other eight-spoke highs."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import json

from Order67FourteenHighFiveXSoleV import (
    COLUMN_PAIRS, equal_columns, mask_of, subtract_column,
)
from Order67FourteenHighFourXNoY import completions
from Order67TerminalScreen import ALL, SIZE, vertices


X = tuple(range(6))
Y = 6
C = (7, 8)
SELECTED = (0, 1, 2, 3) + C
SELECTED_MASK = mask_of(SELECTED)
RESIDUAL = tuple(range(9, SIZE))
OUTSIDE = (4, 5) + RESIDUAL
ROW_DEGREES = (2, 2, 2, 2, 5, 5)
EXPECTED = {
    2: (719, 17575, (17571, 0, 2, 2, 0, 0)),
    3: (294, 4036, (4036, 0, 0, 0, 0, 0)),
    4: (162, 1584, (1584, 0, 0, 0, 0, 0)),
}


def cuts(old_x):
    old_y = tuple(range(old_x)) + C[:4 - old_x]
    old_positions = mask_of(i for i, v in enumerate(SELECTED) if v in old_y)
    capacity = subtract_column(ROW_DEGREES, old_positions)
    for i, first in enumerate(COLUMN_PAIRS):
        after_first = subtract_column(capacity, first)
        for second in COLUMN_PAIRS[i:]:
            left = subtract_column(after_first, second)
            yield from equal_columns(left, 0, len(RESIDUAL), (old_positions, first, second))


def bare_completions(columns):
    adjacency = [0] * SIZE
    for v, column in zip((Y,) + OUTSIDE, columns):
        adjacency[v] = mask_of(SELECTED[i] for i in vertices(column))
        for u in vertices(adjacency[v]):
            adjacency[u] |= 1 << v
    # The two omitted X and Y already have their full high degrees.
    yield from completions(adjacency, tuple(range(RESIDUAL[0])))


@cache
def maximum_spokes(high_degree):
    for spokes in range(7, -1, -1):
        grade = high_degree + spokes
        if 6 <= grade <= 11 and grade + spokes <= 17 and (grade < 11 or spokes >= 5):
            return spokes
    return None


@cache
def candidate_supports(mark, retained):
    available = ALL ^ (retained | (1 << mark))
    return tuple((entrants, retained | mask_of(entrants))
                 for entrants in combinations(vertices(available), 4))


def has_terminal(adjacency, deficits, mark):
    retained = adjacency[mark]
    retained_deficit = sum(deficits[v] for v in vertices(retained))
    y_triple = (1 << Y) | (SELECTED_MASK & ~adjacency[Y])
    for entrants, chosen in candidate_supports(mark, retained):
        if mark in SELECTED and (chosen & SELECTED_MASK).bit_count() > 2:
            continue
        spent = retained_deficit + sum(deficits[v] for v in entrants)
        spent += (chosen & y_triple == y_triple)
        if spent > 4 or any(adjacency[v] & chosen for v in entrants):
            continue
        for v in vertices(ALL ^ (chosen | (1 << mark))):
            spent += max(0, 2 - (adjacency[v] & chosen).bit_count())
            if spent > 4:
                break
        else:
            return True
    return False


def replay(old_x):
    counts = Counter()
    for columns in cuts(old_x):
        counts["cuts"] += 1
        for adjacency in bare_completions(columns):
            counts["completions"] += 1
            other = [maximum_spokes(adjacency[v].bit_count()) for v in RESIDUAL]
            if any(c is None for c in other):
                counts["without_labels"] += 1
                continue
            spokes = [8] * len(X) + [7, 6, 6] + other
            deficits = [8 - c for c in spokes]
            for mark in X:
                if not has_terminal(adjacency, deficits, mark):
                    counts[mark] += 1
                    break
            else:
                raise SystemExit(f"Surviving cut for {old_x} old X: {adjacency}")
    totals = counts["cuts"], counts["completions"], tuple(counts[i] for i in X)
    if totals != EXPECTED[old_x] or counts["without_labels"]:
        raise SystemExit(f"Unexpected replay totals at {old_x} old X: {totals}")
    return {"cuts": totals[0], "completions": totals[1], "first_failed_mark": totals[2]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--old-x", choices=(2, 3, 4), type=int, action="append")
    args = parser.parse_args()
    for old_x in (2, 3, 4) if args.old_x is None else args.old_x:
        print(json.dumps({"old_x": old_x, **replay(old_x)}), flush=True)


if __name__ == "__main__":
    main()
