"""Independently replay the sorted rooted census and check the recorded raw cuts."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path


ROOT = 13
OLD = 5
OUTSIDE = 8
ROOT_RANKS = {
    (5, 0): 10,
    (4, 2): 4,
    (5, 1): 5,
    (5, 2): 5,
    (4, 4): 0,
    (5, 3): 1,
    (5, 4): 1,
}
FLOORS = {9: 52, 10: 63, 11: 74, 12: 84}


def members(mask):
    """Yield set-bit indices in increasing order."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent_masks(graph):
    masks = [0]
    for i, row in enumerate(graph):
        if row & (1 << i):
            raise ValueError("Loop in adjacency table")
        masks += [mask | (1 << i) for mask in masks if not mask & row]
    return masks


def geometry(outside, rows):
    old = tuple((1 << ROOT) | (mask << OLD) for mask in rows)
    tail = tuple(
        (mask << OLD) | sum((1 << i) for i, row in enumerate(rows) if row & (1 << j))
        for j, mask in enumerate(outside)
    )
    return (*old, *tail, (1 << OLD) - 1)


def automorphisms(outside):
    degree = tuple(row.bit_count() for row in outside)
    indices = tuple(range(OUTSIDE))
    return [
        perm for perm in permutations(indices)
        if all(degree[i] == degree[perm[i]] for i in indices)
        and all(
            bool(outside[i] & (1 << j)) == bool(outside[perm[i]] & (1 << perm[j]))
            for i in indices for j in indices
        )
    ]


def mask_images(perm, allowed):
    return {mask: sum(1 << perm[j] for j in members(mask)) for mask in allowed}


def optimistic_supports(graph):
    degree = [row.bit_count() for row in graph]
    deficits = [(d >= 3) + (d >= 4) for d in degree]
    global_supported = False
    root_supported = False
    for mask in independent_masks(graph):
        width = mask.bit_count()
        global_budget = 4 if 6 <= width <= 12 and not global_supported else None
        old_count = (mask & ((1 << OLD) - 1)).bit_count()
        root_budget = None
        if not root_supported and not mask & (1 << ROOT):
            root_budget = ROOT_RANKS.get((old_count, width - old_count))
        if global_budget is None and root_budget is None:
            continue
        root_cost = sum(deficits[i] for i in members(mask)) + sum(
            max(0, 2 - (mask & graph[i]).bit_count())
            for i in range(ROOT) if not mask & (1 << i)
        )
        if global_budget is not None:
            root_short = 0 if mask & (1 << ROOT) else max(0, 2 - old_count)
            global_supported = root_cost + root_short <= global_budget
        if root_budget is not None:
            root_supported = root_cost <= root_budget
        if global_supported and root_supported:
            return True
    return False


def census(outside, allowed, images):
    counts = dict(rooted=0, degree_legal=0, optimistic=0)
    survivors = []
    for rows in combinations_with_replacement(allowed, OLD):
        if any(tuple(sorted(image[row] for row in rows)) < rows for image in images):
            continue
        counts["rooted"] += 1
        graph = geometry(outside, rows)
        if max(row.bit_count() for row in graph) > OLD:
            continue
        counts["degree_legal"] += 1
        if optimistic_supports(graph):
            counts["optimistic"] += 1
            survivors.append(rows)
    return counts, survivors


def raw_row_profiles(graph):
    profiles = []
    for mask in independent_masks(graph):
        support = tuple(members(mask))
        crossing = tuple((mask & row).bit_count() for row in graph)
        excess = sum(max(0, count - 2) for count in crossing)
        profiles.append((mask, support, crossing, excess))
    return profiles


def has_local_raw_support(profiles, degree, caps, center):
    grade = degree[center] + caps[center]
    for size in range(grade, 13):
        moves = size - grade
        for mask, support, crossing, excess in profiles:
            if mask & (1 << center):
                continue
            kept = crossing[center]
            lost = degree[center] - kept
            old_lows = max(0, caps[center] - moves + lost)
            if lost > moves or len(support) > min(size - old_lows, degree[center] + 2 * moves - lost):
                continue
            center_charge = max(0, kept + old_lows - 2)
            offcenter = excess - max(0, kept - 2)
            raw = 5 * (size - len(support)) + sum(degree[i] + caps[i] for i in support)
            if raw >= FLOORS[size] + center_charge + offcenter:
                return True
    return False


def replay_raw_cuts(outside, record):
    graph = geometry(outside, record["rows"])
    degree = tuple(row.bit_count() for row in graph)
    caps = [min(7, 9 - h) if h < OLD else 10 - h for h in degree]
    assert list(graph) == record["adjacency_masks"]
    assert caps == record["initial_spoke_caps"] and caps[ROOT] == 5
    profiles = raw_row_profiles(graph)
    for center, grade in zip(record["cuts"], record["cut_grades"], strict=True):
        assert 0 <= center < ROOT
        assert grade in (9, 10) and grade == degree[center] + caps[center]
        assert not has_local_raw_support(profiles, degree, caps, center), (record["rows"], center)
        caps[center] -= 1
    for _, support, _, excess in profiles:
        if len(support) <= 12:
            raw = 5 * (12 - len(support)) + sum(degree[i] + caps[i] for i in support)
            assert raw < 84 + excess, (record["rows"], support)


def orbit_catalogue(survivors, permutations_, images):
    all_rows = set()
    all_orders = set()
    records = []
    for rows in survivors:
        orbit = {}
        for i, image in enumerate(images):
            mapped = [image[row] for row in rows]
            order = tuple(sorted(range(OLD), key=mapped.__getitem__))
            orbit.setdefault(tuple(mapped[j] for j in order), (i, order))
        assert min(orbit) == rows and all_rows.isdisjoint(orbit), rows
        all_rows.update(orbit)
        all_orders.update(order for _, order in orbit.values())
        records.append([orbit[image] for image in sorted(orbit)])
    old_orders = sorted(all_orders)
    return {
        "outside_permutations": permutations_,
        "old_orders": old_orders,
        "records": [[(i, old_orders.index(order)) for i, order in orbit] for orbit in records],
        "distinct_sorted_images": len(all_rows),
        "orbit_size_distribution": dict(sorted(Counter(map(len, records)).items())),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orbits", type=Path, help="Write the exact relabeling tables as JSON.")
    options = parser.parse_args()
    archive = Path(__file__).with_name("raw-cases.json")
    data = json.loads(archive.read_text(encoding="utf-8"))
    outside = data["outside_masks"]
    assert len(outside) == OUTSIDE
    assert all(
        bool(outside[i] & (1 << j)) == bool(outside[j] & (1 << i))
        for i in range(OUTSIDE) for j in range(OUTSIDE)
    )
    assert all(not outside[i] & outside[j] for i, row in enumerate(outside) for j in members(row))
    allowed = sorted(independent_masks(outside))
    permutations_ = automorphisms(outside)
    images = [mask_images(perm, allowed) for perm in permutations_]
    counts, survivors = census(outside, allowed, images)
    assert counts == data["coverage_counts"], counts
    assert survivors == [tuple(record["rows"]) for record in data["records"]]
    assert len(survivors) == data["record_count"]
    for record in data["records"]:
        replay_raw_cuts(outside, record)
    orbits = orbit_catalogue(survivors, permutations_, images)
    if options.orbits:
        options.orbits.write_text(json.dumps(orbits, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Verified census {counts}, raw cuts and {orbits['distinct_sorted_images']} sorted images.")


if __name__ == "__main__":
    main()
