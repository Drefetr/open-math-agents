"""Replay the order-67 packing exclusions for exactly three high vertices."""

import argparse
from collections import Counter, defaultdict
from functools import cache
import gzip
from hashlib import file_digest
from itertools import combinations_with_replacement
from pathlib import Path

from Order67PackingCheck import (
    CATALOGUE_SHA256,
    EDGE_FLOOR,
    RAMSEY,
    Profile,
    cheap_cost,
    eligible_limit,
    read_catalogue,
    refined_cost,
)


R44_DATA = {
    12: (1_449_166, 26, "4cc7e477d544808d260c61422fe7017dd57d683ac7cc56262dbe991f8463e18f"),
    13: (1_184_231, 33, "a76a78c94ae8e5bdba295516425da34f0efd9fd323ec1bb697e01a744c577467"),
}
COUNT_BITS = bytes((value - 63).bit_count() if 63 <= value <= 126 else 0
                   for value in range(256))
refined = cache(refined_cost)


def check_hash(path, digest):
    with path.open("rb") as stream:
        assert file_digest(stream, "sha256").hexdigest() == digest, path


def check_r44_floors(directory):
    floors = {}
    for n, (row_count, minimum, digest) in R44_DATA.items():
        path = directory / f"r44_{n}.g6.gz"
        check_hash(path, digest)
        row_width = 1 + (n * (n - 1) // 2 + 5) // 6
        count = 0
        found = n * (n - 1) // 2
        with gzip.open(path, "rb") as stream:
            for row in stream:
                row = row.rstrip(b"\r\n")
                assert len(row) == row_width and row[0] == n + 63
                found = min(found, sum(row[1:].translate(COUNT_BITS)))
                count += 1
        assert count == row_count and found == minimum
        floors[n] = found
        print("Complete (4,4) row", n, "graphs", count, "edge floor", found)
    return floors


def ten_set_budget_states():
    """Ten maximum independent anchors with effective bare sum at most 56."""
    profiles = list(combinations_with_replacement(range(5), 10))
    counts = Counter()
    for z in range(18):
        covered = 57 - z
        small_part, large_parts = divmod(z, 3)
        turan_edges = 3 * small_part * (small_part - 1) // 2 + large_parts * small_part
        # A balanced union of three cliques of maximum size at least four is forbidden.
        if small_part + (large_parts > 0) >= 4:
            turan_edges += 1
        degree_edges = (z * max(0, z - RAMSEY[3]) + 1) // 2
        for groups in profiles:
            private = sum(groups)
            effective = 2 * covered - private
            if private > covered or not 0 <= effective <= 56:
                continue
            cost = sum(max(0, z + 1 - RAMSEY[5 - p]) for p in groups if p)
            unique = 2 * (10 - groups.count(4))
            ceiling = (12 * z - cost - max(0, z - unique)) // 2
            for e in range(max(turan_edges, degree_edges), ceiling + 1):
                counts[effective, z, e] += 1
    return counts


def low_nine_states(minimum_bare_sum, ordinary_allowance):
    """Nine low anchors maximal in the host, with clique low private fibers."""
    profiles = list(combinations_with_replacement(range(6), 9))
    states = defaultdict(list)
    for bare_sum in range(minimum_bare_sum, 46):
        for z in range(58 - bare_sum, 25):
            lower_private = 2 * (58 - z) - bare_sum
            for groups in profiles:
                if sum(groups) < lower_private:
                    continue
                unique = 2 * (9 - groups.count(5)) + ordinary_allowance
                base_cost = sum(cheap_cost(z, p) for p in groups)
                ceiling = (12 * z - base_cost - max(0, z - unique)) // 2
                for e in range(EDGE_FLOOR[z], ceiling + 1):
                    slack = 12 * z - 2 * e - sum(refined(z, e, p) for p in groups)
                    if slack >= max(0, z - unique):
                        threshold = min((p for p in groups if p < 5), default=25)
                        states[z, e].append(Profile(bare_sum, groups, slack, unique, threshold))
    return states


def optimal_nine_states():
    """A z-maximal maximum nine-set of effective bare sum at most 46."""
    profiles = list(combinations_with_replacement(range(6), 9))
    states = defaultdict(list)
    for effective in range(44, 47):
        for z in range(58 - effective, 25):
            covered = 58 - z
            for groups in profiles:
                private = sum(groups)
                if private > covered or private != 2 * covered - effective:
                    continue
                unsaturated = [p for p in groups if p < 5]
                unique = 2 * len(unsaturated)
                base_cost = sum(cheap_cost(z, p) for p in groups)
                ceiling = (12 * z - base_cost - max(0, z - unique)) // 2
                for e in range(EDGE_FLOOR[z], ceiling + 1):
                    slack = 12 * z - 2 * e - sum(refined(z, e, p) for p in groups)
                    if slack >= max(0, z - unique):
                        states[z, e].append(Profile(effective, groups, slack, unique,
                                                    min(unsaturated, default=25)))
    return states


def exclude_states(label, states, catalogue, exceptional_eligible):
    for (z, e), profiles in sorted(states.items()):
        maxima = [eligible_limit(catalogue[z, e], p.eligible_degree) for p in profiles]
        assert all(z - min(p.unique_limit, eligible + exceptional_eligible) > p.slack
                   for p, eligible in zip(profiles, maxima))
        print(label, z, e, "profiles", len(profiles), "maximum eligible", max(maxima), "survivors", 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r45_archive", type=Path, help="McKay's r45extreme.tar.gz")
    parser.add_argument("r44_directory", type=Path, help="directory with r44_12.g6.gz and r44_13.g6.gz")
    args = parser.parse_args()
    check_hash(args.r45_archive, CATALOGUE_SHA256)
    ten = ten_set_budget_states()
    assert ten == {(56, 12, 19): 7, (56, 12, 20): 7, (56, 12, 21): 4, (56, 13, 26): 9}
    floors = check_r44_floors(args.r44_directory)
    assert all(e < floors[z] for _, z, e in ten)
    print("Ten-set budget states excluded", dict(sorted(ten.items())))
    assert not low_nine_states(minimum_bare_sum=44, ordinary_allowance=0)
    print("Low maximum nine-sets excluded by arithmetic")
    low = low_nine_states(minimum_bare_sum=42, ordinary_allowance=3)
    assert {key: len(profiles) for key, profiles in low.items()} == {(16, 32): 7}
    assert all(p.bare_sum == 45 for p in low[16, 32])
    optimal = optimal_nine_states()
    counts = Counter((p.bare_sum, z, e) for (z, e), profiles in optimal.items() for p in profiles)
    assert counts == {(46, 15, 27): 5, (46, 16, 32): 11, (46, 16, 33): 8,
                      (46, 17, 41): 1, (46, 19, 57): 1}
    catalogue = read_catalogue(args.r45_archive, low.keys() | optimal.keys())
    exclude_states("Maximal low nine-set", low, catalogue, exceptional_eligible=3)
    exclude_states("Optimal nine-set", optimal, catalogue, exceptional_eligible=0)
    print("All three-high packing checks passed.")


if __name__ == "__main__":
    main()
