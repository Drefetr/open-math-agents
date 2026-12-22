"""Replay the two-high order-67 packing checks with McKay's catalogue.

Erdos 151 Order 67 Proof.md records the definitions, coverage premises, and
how the proof uses this replay. It credits the packing inputs and graph6
catalogue to Ed721 and McKay.
"""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import file_digest
from itertools import combinations_with_replacement
from pathlib import Path
import tarfile


RAMSEY = (0, 1, 4, 9, 18, 25)
EDGE_FLOOR = (0, 0, 0, 0, 0, 1, 2, 3, 4, 6, 8, 10, 12, 17, 22, 27, 32, 41, 50, 57, 68, 77, 88, 101, 116)
CATALOGUE_SHA256 = "9cfac9dbd1c209cfa342e5d5424df2a7a3fbb008ca00bf0a992e5bbe72f925b6"


@dataclass(frozen=True)
class Profile:
    bare_sum: int
    groups: tuple[int, ...]
    slack: int
    unique_limit: int
    eligible_degree: int


def cheap_cost(z, p):
    return max(0, z + 1 - RAMSEY[6 - p]) if p else 0


def low_nine_states():
    states = defaultdict(list)
    profiles = list(combinations_with_replacement(range(6), 9))
    for bare_sum in range(42, 46):
        for z in range(58 - bare_sum, 25):
            minimum_private = 2 * (58 - z) - bare_sum
            for groups in profiles:
                if sum(groups) < minimum_private:
                    continue
                cost = sum(cheap_cost(z, p) for p in groups)
                unique = 2 * (9 - groups.count(5)) + 2
                maximum_edges = (12 * z - cost - max(0, z - unique)) // 2
                for e in range(EDGE_FLOOR[z], maximum_edges + 1):
                    states[z, e].append(Profile(bare_sum, groups, 12 * z - 2 * e - cost,
                                                unique, min(groups)))
    return states


def refined_cost(z, e, p):
    if p == 0:
        return 0
    if p == 5:
        return z
    s = 6 - p
    possible = [t for t in range(min(z + 1, RAMSEY[s]))
                if t * max(0, t - RAMSEY[s - 1]) <= 2 * e]
    return z - max(possible)


def marked_nine_states():
    states = defaultdict(list)
    low_profiles = list(combinations_with_replacement(range(6), 8))
    for bare_sum in range(44, 47):
        for z in range(58 - bare_sum, 25):
            outside_covered = 58 - z
            for marked in range(6):
                for lows in low_profiles:
                    groups = (marked, *lows)
                    private = sum(groups)
                    shared = outside_covered - private
                    extra = private - 2 * outside_covered + bare_sum
                    if not 0 <= extra <= bare_sum - 44 or shared < 6 - marked:
                        continue
                    if bare_sum == 46 and any(5 - p > shared for p in lows):
                        continue
                    unsaturated = [p for p in lows if p < 5]
                    unique = 2 * len(unsaturated)
                    threshold = min(unsaturated, default=17)
                    base_cost = sum(cheap_cost(z, p) for p in groups)
                    maximum_edges = (12 * z - base_cost) // 2
                    for e in range(EDGE_FLOOR[z], maximum_edges + 1):
                        cost = sum(refined_cost(z, e, p) for p in groups)
                        slack = 12 * z - 2 * e - cost
                        if z - unique <= slack:
                            states[z, e].append(Profile(bare_sum, groups, slack, unique, threshold))
    return states


def graph6_neighbors(row, n, edge_count):
    assert row[0] - 63 == n
    neighbors = [0] * n
    bits = iter(((byte - 63) >> shift) & 1 for byte in row[1:] for shift in range(5, -1, -1))
    for v in range(n):
        for u in range(v):
            if next(bits):
                neighbors[u] |= 1 << v
                neighbors[v] |= 1 << u
    assert sum(mask.bit_count() for mask in neighbors) == 2 * edge_count
    assert not any(bits)
    return neighbors


def potential_bare_degrees(row, n, edge_count):
    neighbors = graph6_neighbors(row, n, edge_count)
    return [sum(bool(a & (1 << v)) and not (a & b) for v, b in enumerate(neighbors))
            for a in neighbors]


def read_catalogue(path, keys, summarize=potential_bare_degrees):
    names = {f"r45extreme/r45{z}.{e}.g6": (z, e) for z, e in keys}
    rows = {}
    with tarfile.open(path, mode="r|gz") as archive:
        for member in archive:
            if member.name in names:
                z, e = names[member.name]
                data = archive.extractfile(member).read().splitlines()
                assert data
                rows[z, e] = [summarize(row, z, e) for row in data]
    return rows


def eligible_limit(degrees, threshold):
    return max(sum(d >= threshold for d in row) for row in degrees)


def check_low_nines(states, catalogue):
    survivors = {}
    for (z, e), profiles in states.items():
        for profile in profiles:
            max_unique = profile.unique_limit
            if (z, e) in catalogue:
                max_unique = min(max_unique, 2 + eligible_limit(
                    catalogue[z, e], profile.eligible_degree))
            if z - max_unique <= profile.slack:
                survivors[z, e] = max_unique
                assert profile.bare_sum == 45 and profile.groups == (2, 2, *([5] * 7))
                # Saturated groups require seven times z edges. A small group
                # can be chosen with at most one incoming edge when the spare is two.
                spare = 12 * z - 2 * e - (z - max_unique) - 7 * z
                assert 0 <= spare <= 2
                # If the remaining z-1 vertices had independence <=3,
                # R(4,3)=9 forces minimum degree at least (z-1)-9.
                assert 2 * e < (z - 1) * (z - 1 - RAMSEY[3])
    assert survivors == {(16, 32): 2, (16, 33): 2, (16, 34): 6, (16, 35): 6}
    print("Low nine-set catalogue survivors and uniqueness caps", dict(sorted(survivors.items())))


def check_marked_nines(states, catalogue):
    counts = Counter((p.bare_sum, z, e) for (z, e), profiles in states.items() for p in profiles)
    assert counts == {(46, 15, 27): 5, (46, 16, 32): 27, (46, 16, 33): 8,
                      (46, 17, 41): 1, (46, 19, 57): 1}
    print("Marked nine-set numerical profiles", dict(sorted(counts.items())))
    for (z, e), profiles in sorted(states.items()):
        maxima = [eligible_limit(catalogue[z, e], p.eligible_degree) for p in profiles]
        assert all(z - min(p.unique_limit, eligible) > p.slack
                   for p, eligible in zip(profiles, maxima))
        print((z, e), "maximum eligible", max(maxima), "survivors", 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, help="McKay's r45extreme.tar.gz")
    args = parser.parse_args()
    with args.catalogue.open("rb") as archive:
        assert file_digest(archive, "sha256").hexdigest() == CATALOGUE_SHA256
    low = low_nine_states()
    marked = marked_nine_states()
    catalogue = read_catalogue(args.catalogue, low.keys() | marked.keys())
    print("Low nine-set numerical profiles", {key: len(items) for key, items in sorted(low.items())})
    check_low_nines(low, catalogue)
    check_marked_nines(marked, catalogue)
    print("Both packing exclusions passed.")


if __name__ == "__main__":
    main()
