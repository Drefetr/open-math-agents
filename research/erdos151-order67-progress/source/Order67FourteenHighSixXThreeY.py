"""Replay three Y terminals with six X and no lower eight-spoke highs."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json

from Order67FourteenHighFiveXNoY import edge_assignments, mask_of
from Order67TerminalScreen import SIZE, vertices


Y_START = 6
Y_END = 9
TYPES = {"X": (10, 8), "Y": (11, 7), "A": (10, 7), "C": (11, 6),
         "D": (10, 6), "P": (11, 5)}

# Each triple gives the numbers of X and other Y, then the types of the
# remaining choices.
PROFILES = (
    (2, 2, "AA"),
    (3, 1, "AC"), (3, 2, "D"), (3, 2, "A"), (3, 2, "C"),
    (4, 0, "CC"), (4, 1, "P"), (4, 1, "C"), (4, 2, ""),
)

# The key counts marks choosing both other Y and marks choosing neither.
# Each value counts normalized patterns, typed memberships and memberships
# with a bare high cut.
EXPECTED = {
    (0, 0): (38, 99, 0), (0, 1): (21, 99, 0), (0, 2): (3, 20, 0), (0, 3): (1, 240, 0),
    (1, 0): (105, 302, 0), (1, 1): (30, 74, 0), (1, 2): (5, 32, 0),
    (2, 0): (75, 0, 0), (2, 1): (15, 0, 0), (3, 0): (35, 0, 0),
}


def terminal_patterns():
    alternatives = [tuple((profile, mask_of(peers))
                          for profile, (_, other_y, _) in enumerate(PROFILES)
                          for peers in combinations((v for v in range(3) if v != mark), other_y))
                    for mark in range(3)]
    renamings = tuple(permutations(range(3)))
    for pattern in product(*alternatives):
        for rename in renamings:
            renamed = [None] * 3
            for mark, (profile, peers) in enumerate(pattern):
                renamed[rename[mark]] = profile, mask_of(rename[v] for v in vertices(peers))
            if tuple(renamed) < pattern:
                break
        else:
            yield pattern


@cache
def membership_lists(first, targets, places):
    """Sorted nonempty membership columns with the given row counts."""
    if not any(targets):
        return ((),)
    if not places or max(targets) > places:
        return ()
    results = []
    for membership in range(first, 8):
        remaining = tuple(degree - ((membership >> i) & 1) for i, degree in enumerate(targets))
        if min(remaining) >= 0:
            results.extend((membership, *tail) for tail in membership_lists(membership, remaining, places - 1))
    return tuple(results)


def typed_memberships(pattern):
    profiles = tuple(PROFILES[profile] for profile, _ in pattern)
    y_columns = tuple(mask_of(i for i, (_, peers) in enumerate(pattern) if peers & (1 << j))
                      for j in range(3))
    x_options = membership_lists(1, tuple(x_count for x_count, _, _ in profiles), 6)
    kinds = tuple(kind for kind in "ACDP" if any(kind in generic for _, _, generic in profiles))
    generic_options = [membership_lists(1, tuple(generic.count(kind) for _, _, generic in profiles), 5)
                       for kind in kinds]
    chosen_y = tuple((i, j) for i, (_, peers) in enumerate(pattern) for j in vertices(peers))
    for x in x_options:
        x_columns = (0,) * (6 - len(x)) + x
        for grouped in product(*generic_options):
            generic_count = sum(map(len, grouped))
            if generic_count > 5:
                continue
            generic_columns = sum(grouped, ())
            columns = x_columns + y_columns + generic_columns + (0,) * (5 - generic_count)
            labels = "XXXXXXYYY" + "".join(kind * len(group) for kind, group in zip(kinds, grouped))
            labels += "?" * (5 - generic_count)
            supports = tuple(mask_of(v for v, column in enumerate(columns) if column & (1 << i))
                             for i in range(3))
            # Each chosen Y introduces two new highs at its own terminal.
            # Two common low-bare choices would overfill its discarded low.
            low_bare = mask_of(v for v, label in enumerate(labels) if label in "XYAC")
            if any((supports[i] & supports[j] & low_bare).bit_count() > 1 for i, j in chosen_y):
                continue
            yield columns, labels, supports


def has_high_cut(columns, labels, supports):
    neighbors = [dict() for _ in range(SIZE)]
    edge_count = 0
    for a, b in combinations(range(SIZE), 2):
        if columns[a] & columns[b] or labels[a] == labels[b] == "?":
            continue
        if Y_START <= a < Y_END and not columns[b] & (1 << (a - Y_START)):
            continue
        if Y_START <= b < Y_END and not columns[a] & (1 << (b - Y_START)):
            continue
        neighbors[a][b] = neighbors[b][a] = 1 << edge_count
        edge_count += 1

    rows = set()
    for v, label in enumerate(labels):
        if label != "?":
            grade, lows = TYPES[label]
            high_degree = grade - lows
            rows.add((sum(neighbors[v].values()), high_degree, high_degree))

    for i, support in enumerate(supports):
        deficit = sum(8 - TYPES[labels[v]][1] for v in vertices(support))
        grade = sum(TYPES[labels[v]][0] for v in vertices(support))
        for v in range(SIZE):
            if v == i + Y_START or support & (1 << v):
                continue
            crossings = sum(bit for u, bit in neighbors[v].items() if support & (1 << u))
            # Total shortage is at most four minus the deficit. Excess at
            # any high is at most the grade slack above 62.
            rows.add((crossings, deficit - 2, grade - 60))
    if any(mask.bit_count() < low for mask, low, _ in rows):
        return False
    ordered = sorted(rows, key=lambda row: (row[0].bit_count(), row))
    triangles = [neighbors[a][b] | neighbors[a][c] | neighbors[b][c]
                 for a, b, c in combinations(range(SIZE), 3)
                 if b in neighbors[a] and c in neighbors[a] and c in neighbors[b]]
    return next(edge_assignments((1 << edge_count) - 1, ordered, triangles), None) is not None


def replay():
    totals = {key: Counter(patterns=0, memberships=0, with_cut=0) for key in EXPECTED}
    for pattern in terminal_patterns():
        widths = tuple(peers.bit_count() for _, peers in pattern)
        counts = totals[widths.count(2), widths.count(0)]
        counts["patterns"] += 1
        for columns, labels, supports in typed_memberships(pattern):
            counts["memberships"] += 1
            if has_high_cut(columns, labels, supports):
                counts["with_cut"] += 1
                print(json.dumps({"surviving_pattern": pattern, "columns": columns, "labels": labels}), flush=True)
    for key, expected in EXPECTED.items():
        counts = totals[key]
        observed = (counts["patterns"], counts["memberships"], counts["with_cut"])
        if observed != expected:
            raise SystemExit(f"Unexpected counts for scope {key}: {observed}")
        print(json.dumps({"broad_y": key[0], "omitting_y": key[1], **counts}), flush=True)


if __name__ == "__main__":
    replay()
