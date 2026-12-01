"""Replay all three Y supports with seven X and zero or one lower eight."""

from collections import Counter
from itertools import combinations, permutations, product
import json

from Order67FourteenHighFiveXNoY import edge_assignments, mask_of
from Order67FourteenHighSixXThreeY import PROFILES, membership_lists
from Order67TerminalScreen import SIZE, vertices


Y_START = 7
Y_END = 10
GRADE_AND_LOW = {
    "X": (10, 8), "Y": (11, 7), "V": (9, 8), "A": (10, 7),
    "C": (11, 6), "D": (10, 6), "P": (11, 5),
}
PROFILES_WITH_V = ((4, 2, ""), (4, 1, "C"), (3, 2, "A"), (2, 2, "VC"))
EXPECTED = {
    0: {(0, 0): (38, 277), (0, 1): (21, 247), (0, 2): (3, 84), (0, 3): (1, 420),
        (1, 0): (105, 524), (1, 1): (30, 139), (1, 2): (5, 70),
        (2, 0): (75, 0), (2, 1): (15, 0), (3, 0): (35, 0)},
    1: {(0, 0): (2, 4), (1, 0): (9, 52), (2, 0): (9, 0), (3, 0): (10, 0)},
}


def terminal_patterns(profiles):
    choices = [tuple((kind, mask_of(peers))
                     for kind, (_, y, _) in enumerate(profiles)
                     for peers in combinations((q for q in range(3) if q != i), y))
               for i in range(3)]
    permutations_y = tuple(permutations(range(3)))
    for pattern in product(*choices):
        for rename in permutations_y:
            renamed = [None] * 3
            for i, (profile, peers) in enumerate(pattern):
                renamed[rename[i]] = (profile, mask_of(rename[q] for q in vertices(peers)))
            if tuple(renamed) < pattern:
                break
        else:
            yield pattern


def typed_memberships(profiles, pattern, g):
    rows = tuple(profiles[p] for p, _ in pattern)
    y_columns = tuple(mask_of(i for i, (_, peers) in enumerate(pattern) if peers & (1 << label))
                      for label in range(3))
    v_columns = (mask_of(i for i, (_, _, other) in enumerate(rows) if "V" in other),) if g else ()
    possible_x_columns = membership_lists(1, tuple(x for x, _, _ in rows), Y_START)
    kinds = tuple(kind for kind in "ACDP" if any(kind in row[2] for row in rows))
    generic_slots = SIZE - Y_END - g
    groups = [membership_lists(1, tuple(other.count(kind) for _, _, other in rows), generic_slots)
              for kind in kinds]
    directed_pairs = tuple((i, j) for i, (_, peers) in enumerate(pattern) for j in vertices(peers))
    for x_chosen in possible_x_columns:
        x_columns = (0,) * (Y_START - len(x_chosen)) + x_chosen
        for generic in product(*groups):
            used = sum(map(len, generic))
            if used > generic_slots:
                continue
            untyped = generic_slots - used
            labels = "X" * Y_START + "YYY" + "V" * g
            labels += "".join(kind * len(group) for kind, group in zip(kinds, generic)) + "?" * untyped
            columns = x_columns + y_columns + v_columns + sum(generic, ()) + (0,) * untyped
            supports = tuple(mask_of(v for v, column in enumerate(columns) if column & (1 << i))
                             for i in range(3))
            low_bare = mask_of(v for v, kind in enumerate(labels) if kind in "XYVAC")
            if all((supports[i] & supports[j] & low_bare).bit_count() <= 1 for i, j in directed_pairs):
                yield columns, labels, supports


def has_cut(columns, labels, supports):
    neighbors = [dict() for _ in range(SIZE)]
    edge_count = 0
    for u, v in combinations(range(SIZE), 2):
        if columns[u] & columns[v] or labels[u] == labels[v] == "?":
            continue
        if Y_START <= u < Y_END and not columns[v] & (1 << (u - Y_START)):
            continue
        if Y_START <= v < Y_END and not columns[u] & (1 << (v - Y_START)):
            continue
        neighbors[u][v] = neighbors[v][u] = 1 << edge_count
        edge_count += 1

    targets = set()
    for v, label in enumerate(labels):
        if label != "?":
            b, c = GRADE_AND_LOW[label]
            targets.add((sum(neighbors[v].values()), b - c, b - c))
    for i, support in enumerate(supports):
        chosen = [GRADE_AND_LOW[labels[v]] for v in vertices(support)]
        grade = sum(b for b, _ in chosen)
        deficit = sum(8 - c for _, c in chosen)
        for v in range(SIZE):
            if v == i + Y_START or support & (1 << v):
                continue
            crossing = sum(bit for u, bit in neighbors[v].items() if support & (1 << u))
            targets.add((crossing, deficit - 2, grade - 60))
    if any(mask.bit_count() < low for mask, low, _ in targets):
        return False
    rows = sorted(targets, key=lambda row: (row[0].bit_count(), row))
    triangles = [neighbors[a][b] | neighbors[a][c] | neighbors[b][c]
                 for a, b, c in combinations(range(SIZE), 3)
                 if b in neighbors[a] and c in neighbors[a] and c in neighbors[b]]
    return next(edge_assignments((1 << edge_count) - 1, rows, triangles), None) is not None


def replay(g):
    profiles = PROFILES_WITH_V if g else PROFILES
    totals = {}
    for pattern in terminal_patterns(profiles):
        widths = tuple(peers.bit_count() for _, peers in pattern)
        key = widths.count(2), widths.count(0)
        counts = totals.setdefault(key, Counter())
        counts["patterns"] += 1
        for columns, labels, supports in typed_memberships(profiles, pattern, g):
            counts["memberships"] += 1
            if has_cut(columns, labels, supports):
                raise ValueError(f"Surviving cut at g={g}: {columns}, {labels}, {supports}")
    actual = {key: (counts["patterns"], counts["memberships"]) for key, counts in totals.items()}
    if actual != EXPECTED[g]:
        raise ValueError(f"Unexpected replay counts at g={g}: {actual}")
    for (both, neither), (patterns, memberships) in sorted(actual.items()):
        print(json.dumps({"g": g, "both": both, "neither": neither,
                          "patterns": patterns, "memberships": memberships, "cuts": 0}), flush=True)


if __name__ == "__main__":
    for lower_eights in EXPECTED:
        replay(lower_eights)
