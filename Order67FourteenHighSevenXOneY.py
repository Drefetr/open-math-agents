"""Replay the sole-Y order-thirteen cut with seven X and three V."""

from collections import Counter
from itertools import combinations

from Order67TerminalScreen import ALL, SIZE, vertices


ROOT_X = (0, 1, 2, 3)
V = (4, 5, 6)
A = 7
Y = 8
OUTSIDE_X = (9, 10, 11)
OTHER = (12, 13)
X = ROOT_X + OUTSIDE_X
ROOT = (1 << Y) - 1
ROOT_DEGREES = (2,) * 4 + (1,) * 3 + (3,)
OUTSIDE_DEGREES = (4, 2, 2, 2, 2, 2)


def mask(items):
    return sum(1 << item for item in items)


def root_cuts():
    """Enumerate columns in sorted order within each equal-type group."""
    options = {d: tuple(combinations(range(6), d)) for d in (1, 2, 3)}
    columns = []

    def visit(remaining, minimum):
        index = len(columns)
        if index == Y:
            assert not any(remaining)
            yield tuple(columns)
            return
        degree = ROOT_DEGREES[index]
        for option, column in enumerate(options[degree]):
            if option < minimum or any(not remaining[i] for i in column):
                continue
            after = tuple(n - (i in column) for i, n in enumerate(remaining))
            if max(after) > Y - index - 1:
                continue
            columns.append(column)
            same_type = index + 1 < Y and degree == ROOT_DEGREES[index + 1]
            yield from visit(after, option if same_type else 0)
            columns.pop()

    yield from visit(OUTSIDE_DEGREES, 0)


def graphs(columns):
    adjacency = [0] * SIZE
    for inside, column in enumerate(columns):
        adjacency[inside] = mask(Y + outside for outside in column)
        for outside in vertices(adjacency[inside]):
            adjacency[outside] |= 1 << inside
    yield adjacency
    p, q = OTHER
    if not adjacency[p] & adjacency[q]:
        adjacency[p] |= 1 << q
        adjacency[q] |= 1 << p
        yield adjacency


def candidates(mark):
    others = tuple(x for x in X if x != mark)
    for picks in combinations(others, 5):
        for a in (A, *OTHER):
            yield mask((*picks, a)), 4, 1, a
    for picks in combinations(others, 4):
        for v in V:
            yield mask((*picks, v, Y)), 4, 1, None
    for picks in combinations(others, 3):
        for v in V:
            for a in (A, *OTHER):
                yield mask((*picks, v, Y, a)), 4, 2, a
    if mark in OUTSIDE_X:
        for lowers in combinations(V, 2):
            yield mask((*others, *lowers)), 1, 0, None
        for picks in combinations(others, 5):
            yield mask((*picks, *V)), 1, 0, None
        for picks in combinations(others, 4):
            for positive in (Y, A, *OTHER):
                yield mask((*picks, *V, positive)), 1, 1, None


OPTIONS = {mark: tuple(candidates(mark)) for mark in X}


def minimum_exclusive(adjacency, mark):
    best = None
    for chosen, budget, deficit, required_a in OPTIONS[mark]:
        if required_a is not None and adjacency[required_a].bit_count() != 3:
            continue
        if adjacency[mark] & ~chosen:
            continue
        if mark in ROOT_X and (chosen & ROOT).bit_count() > 2:
            continue
        if any(adjacency[u] & chosen for u in vertices(chosen)):
            continue
        omitted = ALL ^ (chosen | (1 << mark))
        crossings = [(adjacency[u] & chosen).bit_count() for u in vertices(omitted)]
        shortage = sum(max(0, 2 - count) for count in crossings)
        if deficit + shortage > budget:
            continue
        if budget == 1:
            # The two unnamed highs optimistically have seven low spokes.
            grade = sum(adjacency[u].bit_count() + (8 if u in X or u in V else 7)
                        for u in vertices(chosen))
            excess = sum(max(0, count - 2) for count in crossings)
            if grade - excess < 75:
                continue
        exclusive = (2 if budget == 4 else 4) + deficit
        best = exclusive if best is None else min(best, exclusive)
    return best


def main():
    counts = Counter()
    for columns in root_cuts():
        counts["cuts"] += 1
        for adjacency in graphs(columns):
            counts["graphs"] += 1
            exclusive = [minimum_exclusive(adjacency, mark) for mark in X]
            if None in exclusive:
                counts["terminal"] += 1
            elif sum(exclusive) > 24:
                counts["cover"] += 1
            else:
                counts["survivors"] += 1
    print(dict(counts))
    assert counts == {"cuts": 5390, "graphs": 9005, "terminal": 8297, "cover": 708}


if __name__ == "__main__":
    main()
