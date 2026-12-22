"""Replay the eleven-anchor and marked nine-anchor checks at order 67."""

import argparse
from collections import defaultdict
from itertools import combinations_with_replacement
from pathlib import Path

from Order67PackingCheck import CATALOGUE_SHA256, EDGE_FLOOR, eligible_limit, read_catalogue
from Order67SaturatedCheck import coarse_cost, group_cost, low_nine_possible
from Order67ThreeHighCheck import check_hash


def eleven_residual_edge_floor(z):
    small_part, large_parts = divmod(z, 2)
    turan = small_part * (small_part - 1) + small_part * large_parts
    if small_part + large_parts >= 4:
        turan += 1
    degree = (z * max(0, z - 4) + 1) // 2
    return max(turan, degree)


def eleven_private_group_cost(z, size):
    return (0, 0, max(0, z - 3), max(z, 2 * z - 6))[size]


def eleven_anchor_rows(unique_caps=(2, 2, 2, 0)):
    """Return residual rows with maximum eleven-set budget at most seventy."""
    profiles = list(combinations_with_replacement(range(4), 11))
    rows = []
    for z in range(9):
        covered = 56 - z
        floor = eleven_residual_edge_floor(z)
        for groups in profiles:
            p = sum(groups)
            if p > covered or 2 * covered - p > 70:
                continue
            cap = sum(unique_caps[size] for size in groups)
            cost = sum(eleven_private_group_cost(z, size) for size in groups)
            ceiling = (12 * z - cost - max(0, z - cap)) // 2
            threshold = min((size for size in groups if size < 3), default=9)
            for edges in range(floor, ceiling + 1):
                need = max(0, z - (12 * z - 2 * edges - cost))
                rows.append((z, edges, groups, need, threshold))
    return rows


def marked_nine_rows():
    """Profiles with three marked degree-six anchors and six degree-five anchors."""
    high_groups = list(combinations_with_replacement(range(6), 3))
    low_groups = list(combinations_with_replacement(range(6), 6))
    rows = defaultdict(list)
    for z in range(10, 25):
        covered = 58 - z
        private = 2 * covered - 48
        shared = covered - private
        for highs in high_groups:
            if any(6 - size > shared for size in highs):
                continue
            for lows in low_groups:
                groups = (*highs, *lows)
                if sum(groups) != private or any(5 - size > shared for size in lows):
                    continue
                unsaturated_lows = [size for size in lows if size < 5]
                cap = 2 * len(unsaturated_lows)
                threshold = min(unsaturated_lows, default=25)
                base_cost = sum(coarse_cost(z, size) for size in groups)
                ceiling = (12 * z - base_cost - max(0, z - cap)) // 2
                for edges in range(EDGE_FLOOR[z], ceiling + 1):
                    cost = sum(group_cost(z, edges, size) for size in groups)
                    need = z - (12 * z - 2 * edges - cost)
                    if need <= cap:
                        rows[z, edges].append((groups, need, threshold))
    return rows


def check_marked_nines(archive):
    check_hash(archive, CATALOGUE_SHA256)
    rows = marked_nine_rows()
    missing = {(16, 34), (16, 35)}
    assert rows.keys() == {(16, e) for e in range(32, 36)} | {
        (17, 41), (17, 42), (19, 57), (19, 58)
    }
    catalogue = read_catalogue(archive, rows.keys() - missing)
    assert catalogue.keys() == rows.keys() - missing
    for key, profiles in sorted(rows.items()):
        for groups, need, degree in profiles:
            if key in missing:
                # The written degree bound gives zero eligible vertices in these two rows.
                assert groups == (4,) * 9 and degree == 4
                eligible = 0
            else:
                eligible = eligible_limit(catalogue[key], degree)
            assert need > eligible + 2
        print("Marked row", key, "profiles", len(profiles), "survivors", 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, help="McKay's r45extreme.tar.gz")
    args = parser.parse_args()
    rows = eleven_anchor_rows()
    first = (1, 2, *([3] * 9))
    second = (*([2] * 3), *([3] * 8))
    assert set(rows) == {
        (6, 6, first, 3, 1),
        (6, 6, second, 3, 2),
        (6, 7, second, 5, 2),
    }
    for row in rows:
        print(row)
    assert not low_nine_possible(ordinary_exceptions=5)
    print("A maximal low nine-set with five ordinary exceptions is infeasible.")
    check_marked_nines(args.catalogue)


if __name__ == "__main__":
    main()
