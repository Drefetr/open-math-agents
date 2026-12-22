"""Check the four pure ninths in the fifteen-high shortage-three case."""

from itertools import combinations, combinations_with_replacement, product

LABELS = range(4)
OLD_NINTHS = frozenset((0, 1))
ENTERING_NINTHS = frozenset((2, 3))
ENTERING_MASK = (1 << 2) | (1 << 3)
A, B, P = 4, 5, 6
W = tuple(range(7, 15))
SINGLETONS = (1, 2, 4, 8)
PAIRS = tuple(mask for mask in range(16) if mask.bit_count() == 2)
EXPECTED = {
    "empty": ((27, 0), (27, 0)),
    "two-pairs": ((60, 0), (60, 0)),
    "pair-single": ((87, 0), (75, 0)),
    "mixed-five": ((45, 0), (36, 0)),
    "no-mixed": ((24, 0), (24, 0)),
}


def chosen_columns(profile):
    """Yield chosen W masks at p, the omitted mask sizes and the old W count."""
    if profile == "empty":
        for label in SINGLETONS:
            for u, v in combinations_with_replacement(PAIRS, 2):
                if ENTERING_MASK in (u, v):
                    yield (0, label, u, v), (2, 2, 2, 2), 2
    elif profile == "two-pairs":
        for x, y in combinations_with_replacement(SINGLETONS, 2):
            for u, v in combinations_with_replacement(PAIRS, 2):
                if ENTERING_MASK in (u, v):
                    yield (x, y, u, v), (1, 2, 2, 2), 2
    elif profile == "pair-single":
        for x, y in combinations_with_replacement(SINGLETONS, 2):
            for label, pair in product(SINGLETONS, PAIRS):
                if label & ENTERING_MASK or pair == ENTERING_MASK:
                    yield (x, y, label, pair), (2, 2, 2, 2), 2
    elif profile == "mixed-five":
        for old in combinations_with_replacement(SINGLETONS, 3):
            for u in PAIRS:
                yield (*old, u), (2, 2, 2, 2), 3
    elif profile == "no-mixed":
        for old in combinations_with_replacement(SINGLETONS, 3):
            for u, v in combinations_with_replacement(PAIRS, 2):
                if ENTERING_MASK in (u, v):
                    yield (*old, u, v), (2, 2, 2), 3


def incidences(masks):
    return tuple(sum(mask >> i & 1 for mask in masks) for i in LABELS)


def mask_rows(profile, beta):
    target = tuple(4 - (i in OLD_NINTHS) - (i == beta) for i in LABELS)
    for chosen, omitted_sizes, old_count in chosen_columns(profile):
        remaining = tuple(total - used for total, used in zip(target, incidences(chosen), strict=True))
        crossing_excess = sum(max(0, 2 - count) for count in remaining)
        if crossing_excess > (4 if len(chosen) == 5 else 1):
            continue
        short_options = [(mask,) for mask in SINGLETONS] if 1 in omitted_sizes else [()]
        for short in short_options:
            for pairs in combinations_with_replacement(PAIRS, omitted_sizes.count(2)):
                omitted = (*short, *pairs)
                if incidences(omitted) != remaining:
                    continue
                beta_bit = 1 << beta
                old_at_b = tuple(mask for mask in omitted if not mask & beta_bit)
                other = tuple(mask for mask in omitted if mask & beta_bit)
                if len(old_at_b) != 3 or sum(count > 0 for count in incidences(old_at_b)) != 3:
                    continue
                yield chosen, old_at_b, other, old_count


def known_edges(chosen, old_at_b, other, old_count, beta):
    bare = [set() for _ in range(15)]

    def connect(x, y):
        bare[x].add(y)
        bare[y].add(x)

    for i in OLD_NINTHS:
        connect(A, i)
    connect(A, P)
    connect(B, P)
    connect(B, beta)

    for w, mask in zip(W, chosen + old_at_b + other, strict=True):
        for i in LABELS:
            if mask >> i & 1:
                connect(w, i)
    for w in W[:old_count]:
        connect(w, P)

    first_b_old = len(chosen)
    b_old_vertices = W[first_b_old:first_b_old + 3]
    for w in b_old_vertices:
        connect(w, B)

    ordinary = [neighbors.copy() for neighbors in bare]
    for w in W[old_count:len(chosen)]:
        ordinary[w].add(P)
        ordinary[P].add(w)
    return bare, ordinary, b_old_vertices


def all_four_marks_admit(bare, ordinary, downgraded, beta):
    grade = [9] * 6 + [8] * 9
    grade[downgraded] = 7

    def off_center_excess(mark, highs):
        high_excess = sum(
            max(0, len(neighbors & highs) - 2)
            for v, neighbors in enumerate(bare)
            if v != mark and v not in highs
        )
        discarded_low_excess = A in highs and ENTERING_NINTHS <= highs
        return high_excess + discarded_low_excess

    def raw_enough(mark, highs, size, floor):
        raw = 5 * (size - len(highs)) + sum(grade[x] for x in highs)
        return raw >= floor + off_center_excess(mark, highs)

    for mark in LABELS:
        old_highs = bare[mark]
        if raw_enough(mark, old_highs, 9, 59):
            continue

        # Width six retains four old highs. Width five is possible only
        # when the mark has two old ninths and swaps an old high.
        retained_sets = [old_highs]
        if mark == beta and beta in OLD_NINTHS:
            retained_sets.extend(old_highs - {x} for x in old_highs)
        candidates = set(range(15)) - old_highs - {mark}
        terminal_found = False
        for retained in retained_sets:
            available = sorted(x for x in candidates if not ordinary[x] & retained)
            for u, v in combinations(available, 2):
                if v not in ordinary[u] and raw_enough(mark, retained | {u, v}, 10, 69):
                    terminal_found = True
                    break
            if terminal_found:
                break
        if not terminal_found:
            return False
    return True


def replay(profile, beta):
    tested = surviving = 0
    for chosen, old_at_b, other, old_count in mask_rows(profile, beta):
        tested += 1
        bare, ordinary, b_old_vertices = known_edges(chosen, old_at_b, other, old_count, beta)
        if any(all_four_marks_admit(bare, ordinary, w, beta) for w in b_old_vertices):
            surviving += 1
    return tested, surviving


if __name__ == "__main__":
    for profile, expected in EXPECTED.items():
        actual = tuple(replay(profile, beta) for beta in (0, 2))
        if actual != expected:
            raise ValueError(f"Unexpected shortage-three census for {profile}: {actual}")
        print(profile, actual)
