"""Replay the lone Y twelve with seven X and no lower eights."""

from collections import Counter
from itertools import combinations_with_replacement
import json

from Order67FourteenHighFiveXSoleV import COLUMN_PAIRS, equal_columns, mask_of, subtract_column
from Order67FourteenHighFourXNoY import completions
from Order67FourteenHighSixXLoneY import candidate_supports, maximum_spokes
from Order67TerminalScreen import ALL, SIZE, vertices


X = tuple(range(7))
Y = 7
ROOT_X = X[:4]
ROOT = ROOT_X + (8, 9)
ROOT_MASK = mask_of(ROOT)
RESIDUAL = tuple(range(10, SIZE))
OUTSIDE = X[4:] + RESIDUAL
ROOT_DEGREES = (2, 2, 2, 2, 5, 5)
EXPECTED = {
    2: (1071, 7777, (7751, 0, 13, 13, 0, 0, 0)),
    3: (408, 2233, (2227, 0, 0, 6, 0, 0, 0)),
    4: (198, 918, (918, 0, 0, 0, 0, 0, 0)),
}


def root_cuts(old_x):
    old_positions = mask_of((*range(old_x), *range(4, 8 - old_x)))
    capacity = subtract_column(ROOT_DEGREES, old_positions)
    for omitted_x_columns in combinations_with_replacement(COLUMN_PAIRS, len(X) - len(ROOT_X)):
        left = capacity
        for column in omitted_x_columns:
            left = subtract_column(left, column)
        yield from equal_columns(left, 0, len(RESIDUAL), (old_positions, *omitted_x_columns))


def bare_completions(columns):
    adjacency = [0] * SIZE
    for outside, column in zip((Y, *OUTSIDE), columns):
        adjacency[outside] = mask_of(ROOT[i] for i in vertices(column))
        for inside in vertices(adjacency[outside]):
            adjacency[inside] |= 1 << outside
    yield from completions(adjacency, tuple(range(RESIDUAL[0])))


def has_terminal(adjacency, grades, deficits, mark, discarded_low):
    for entrants, chosen in candidate_supports(mark, adjacency[mark]):
        if mark in ROOT_X and (chosen & ROOT_MASK).bit_count() > 2:
            continue
        if any(adjacency[v] & chosen for v in entrants):
            continue
        low_excess = int(chosen & discarded_low == discarded_low)
        deficit = sum(deficits[v] for v in vertices(chosen))
        grade = sum(grades[v] for v in vertices(chosen))
        if deficit + low_excess > 4 or grade < 60 + low_excess:
            continue
        crossings = [(adjacency[u] & chosen).bit_count()
                     for u in vertices(ALL ^ (chosen | (1 << mark)))]
        shortage = sum(max(0, 2 - count) for count in crossings)
        excess = sum(max(0, count - 2) for count in crossings)
        if deficit + shortage + low_excess <= 4 and grade >= 60 + excess + low_excess:
            return True
    return False


def replay(old_x):
    counts = Counter()
    for columns in root_cuts(old_x):
        counts["cuts"] += 1
        for adjacency in bare_completions(columns):
            counts["graphs"] += 1
            degrees = tuple(row.bit_count() for row in adjacency)
            optional = tuple(maximum_spokes(degrees[v]) for v in RESIDUAL)
            if None in optional:
                counts["without_labels"] += 1
                continue
            spokes = (8,) * len(X) + (7, 6, 6) + optional
            grades = tuple(h + c for h, c in zip(degrees, spokes))
            deficits = tuple(8 - c for c in spokes)
            discarded_low = (1 << Y) | (ROOT_MASK & ~adjacency[Y])
            for mark in X:
                if not has_terminal(adjacency, grades, deficits, mark, discarded_low):
                    counts[mark] += 1
                    break
            else:
                raise ValueError(f"Surviving cut with {old_x} old X: {adjacency}")
    failed = tuple(counts[mark] for mark in X)
    result = counts["cuts"], counts["graphs"], failed
    if result != EXPECTED[old_x] or counts["without_labels"]:
        raise ValueError(f"Unexpected replay counts with {old_x} old X: {counts}")
    return {"old_x": old_x, "cuts": result[0], "graphs": result[1], "first_failed_mark": failed}


def main():
    for old_x in EXPECTED:
        print(json.dumps(replay(old_x)), flush=True)


if __name__ == "__main__":
    main()
