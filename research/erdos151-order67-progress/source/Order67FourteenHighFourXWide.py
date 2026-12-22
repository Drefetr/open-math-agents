"""Replay the zero-V four-X no-Y case with one or two wide terminals.

A wide terminal chooses all three other X. The fixed profiles used here,
their unique exceptional crossings, and the all-A exclusion are derived in
the manuscript. The cuts relax all ordinary edges except the bare low
contacts forced by two high entrants at a deleted low.
"""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json

from Order67FourteenHighFourXNoY import (
    completions, mask_of, membership_multisets, possible_discarded_lows,
)
from Order67TerminalScreen import Projection, SIZE, edge_assignments, vertices


X = tuple(range(4))
X_MASK = (1 << len(X)) - 1
HIGH_PAIRS = tuple(combinations(range(SIZE), 2))

# Counts of A=(10,7), C=(11,6), D=(10,6) and R=(9,7).
PROFILES = {
    "N": (4, 0, 0, 0),
    "0": (3, 0, 0, 0),
    "1": (2, 1, 0, 0),
    "2": (2, 0, 1, 0),
    "3": (1, 1, 0, 1),
}
HIGH_DEGREES = (3, 5, 4, 2)
LOW_DEGREES = (7, 6, 6, 7)
DEFECT = {"N": 0, "0": -1, "1": 1, "2": 0, "3": 0}
MODES = ("0", "1", "2", "3", "00", "01", "02", "03",
         "11", "12", "13", "22", "23", "33")

# Pattern, membership profile, bare cut and retained deletion counts.
EXPECTED = {
    "0": (7, 15694, 142, 0),
    "1": (7, 6965, 0, 0),
    "2": (7, 6965, 0, 0),
    "3": (7, 1960, 0, 0),
    "00": (4, 6308, 10442, 10370),
    "01": (6, 4578, 0, 0),
    "02": (6, 4578, 24, 0),
    "03": (6, 1440, 0, 0),
    "11": (4, 3256, 0, 0),
    "12": (6, 2256, 0, 0),
    "13": (6, 1602, 0, 0),
    "22": (4, 3256, 156, 144),
    "23": (6, 690, 0, 0),
    "33": (4, 844, 0, 0),
}


def x_memberships(flavors):
    options = [
        tuple(combinations((u for u in X if u != mark), 2 if flavor == "N" else 3))
        for mark, flavor in enumerate(flavors)
    ]
    renamings = [
        p for p in permutations(X) if all(flavors[i] == flavors[p[i]] for i in X)
    ]
    for rows in product(*options):
        smallest = min(
            tuple(sorted((p[i], tuple(sorted(p[u] for u in row)))
                         for i, row in enumerate(rows)))
            for p in renamings
        )
        if tuple(enumerate(rows)) == smallest:
            yield tuple(mask_of(i for i, side in enumerate(rows) if u in side) for u in X)


def membership_profiles(flavors, x_masks):
    slots = SIZE - len(X)
    type_counts = zip(*(PROFILES[flavor] for flavor in flavors))
    multisets = [membership_multisets(1, counts, slots) for counts in type_counts]
    for groups in product(*multisets):
        if sum(map(len, groups)) > slots:
            continue
        membership = x_masks + sum(groups, ())
        h = (2,) * len(X)
        c = (8,) * len(X)
        unforced = 0
        for label, group in enumerate(groups):
            if label >= 2:
                # D and R entrants need only be ordinary neighbors of the low.
                unforced |= mask_of(range(len(c), len(c) + len(group)))
            h += (HIGH_DEGREES[label],) * len(group)
            c += (LOW_DEGREES[label],) * len(group)
        yield membership + (0,) * (SIZE - len(membership)), h, c, unforced


def exceptional_vertices(membership, defects):
    """Choose the unique high with an exceptional crossing when needed."""
    for mark, defect in enumerate(defects):
        if not defect:
            yield (None,)
            continue
        yield tuple(
            u for u, appearances in enumerate(membership)
            if u != mark and not (appearances & (1 << mark))
            # Compare the counts of edges between equal-size support
            # differences. Opposite defects, or a defect and an exact cut,
            # cannot compensate for a single exceptional crossing.
            and all(defects[j] == defect for j in vertices(appearances))
        )


def bare_projections(flavors, membership, high_degrees, supports):
    defects = tuple(DEFECT[flavor] for flavor in flavors)
    exceptions = tuple(exceptional_vertices(membership, defects))
    if not all(exceptions):
        return

    allowed = []
    neighbors = [{} for _ in range(SIZE)]
    for u, v in HIGH_PAIRS:
        mu, mv = membership[u], membership[v]
        if mu & mv or not (mu | mv):
            # Edges between two unchosen highs are completed later.
            continue
        if u < len(X) and (mu | mv) != X_MASK:
            # Every X has exactly two crossings whenever omitted, including
            # its own mark. Its high mates have complementary memberships.
            continue
        bit = 1 << len(allowed)
        allowed.append((u, v))
        neighbors[u][v] = bit
        neighbors[v][u] = bit

    degrees = {(sum(neighbors[u].values()), h) for u, h in enumerate(high_degrees)}
    crossings = [
        (u, i, sum(bit for v, bit in neighbors[u].items() if support & (1 << v)))
        for i, support in enumerate(supports)
        for u in range(SIZE)
        if not (support & (1 << u))
    ]
    triangles = [
        neighbors[a][b] | neighbors[a][c] | neighbors[b][c]
        for a, b, c in combinations(range(SIZE), 3)
        if b in neighbors[a] and c in neighbors[a] and c in neighbors[b]
    ]
    available = (1 << len(allowed)) - 1
    for exceptional in product(*exceptions):
        rows = degrees | {
            (row, 2 + defects[i] * (u == exceptional[i])) for u, i, row in crossings
        }
        if any(mask.bit_count() < target for mask, target in rows):
            continue
        rows = sorted(rows, key=lambda target: (target[0].bit_count(), target))
        for selected in edge_assignments(available, rows, triangles):
            adjacency = [0] * SIZE
            for i in vertices(selected):
                u, v = allowed[i]
                adjacency[u] |= 1 << v
                adjacency[v] |= 1 << u
            yield adjacency


def verify_all_a(adjacency, fixed, known_highs, supports):
    """Check the exact type domain for the manuscript's 270 > 265 argument."""
    assert fixed == (8,) * len(X) + (7,) * (SIZE - len(X))
    assert known_highs == (2,) * len(X) + (3,) * (SIZE - len(X))
    assert all(row.bit_count() == h for row, h in zip(adjacency, known_highs))
    assert all(h + c == 10 for h, c in zip(known_highs, fixed))
    assert tuple((support & X_MASK).bit_count() for support in supports) == (3, 3, 2, 2)
    # Every A uses a twelve and supplies at least two exclusive lows.
    # The two wide X supply five each and the two narrow X supply six each.
    assert sum(fixed) + 4 * (2 * 5 + 2 * 6 + 2 * (SIZE - len(X))) == 270


def check(mode, adjacency, fixed, known_highs, supports, counts):
    if mode == "00" and len(fixed) == SIZE:
        verify_all_a(adjacency, fixed, known_highs, supports)
        counts["all_a"] += 1
        return
    for complete in completions(adjacency, fixed):
        counts["completions"] += 1
        projection = Projection(complete, fixed + (-1,) * (SIZE - len(fixed)), supports)
        for labels in projection.labels():
            counts["labels"] += 1
            status, _ = projection.classify(labels, foreign_cover=True)
            if status == "survives":
                raise SystemExit(f"Surviving mode {mode}: {complete}, {supports}, {labels}")
            counts[status] += 1


def replay(mode):
    flavors = tuple(mode + "N" * (len(X) - len(mode)))
    counts = Counter(patterns=0, profiles=0, cuts=0, pairings=0)
    for x_masks in x_memberships(flavors):
        counts["patterns"] += 1
        for membership, h, c, unforced in membership_profiles(flavors, x_masks):
            counts["profiles"] += 1
            supports = tuple(mask_of(v for v, appearances in enumerate(membership)
                                    if appearances & (1 << mark)) for mark in X)
            assert all(support.bit_count() == 6 for support in supports)
            for adjacency in bare_projections(flavors, membership, h, supports):
                counts["cuts"] += 1
                if possible_discarded_lows(adjacency, supports, unforced=unforced):
                    counts["pairings"] += 1
                    check(mode, adjacency, c, h, supports, counts)

    print(json.dumps({"mode": mode, **counts}), flush=True)
    observed = tuple(counts[key] for key in ("patterns", "profiles", "cuts", "pairings"))
    assert observed == EXPECTED[mode], (mode, observed)
    if mode == "00":
        assert counts["all_a"] == 10368
        assert counts["completions"] == 4
        assert counts["labels"] == counts["incidence"] == 88
    if mode == "22":
        assert counts["completions"] == 144
        assert counts["labels"] == counts["incidence"] == 144


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=MODES, help="Optional single profile to replay.")
    args = parser.parse_args()
    for mode in (args.mode,) if args.mode is not None else MODES:
        replay(mode)


if __name__ == "__main__":
    main()
