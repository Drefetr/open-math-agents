"""Check the marked five-spoke hub with at most one other nonadjacent degree-nine high."""

import argparse
from pathlib import Path

from Order67NineAnchorCheck import LINK_CAP, cost_floor
from Order67SaturatedCheck import budget_states
from Order67SixHighCheck import nine_contact_savings
from Order67TenAnchorCheck import check_catalogue
from Order67ThreeHighCheck import check_hash


R44_SIXTEEN_SHA256 = "b9a7c89cf999d64c976c877891d06f828ce2e846f5ddfa72bb402f2ddd57b927"


def check_density_inputs(directory):
    assert check_catalogue(directory, 15) == 50
    path = directory / "r44_16.g6"
    check_hash(path, R44_SIXTEEN_SHA256)
    graphs = path.read_bytes().splitlines()
    assert len(graphs) == 2
    for graph in graphs:
        assert len(graph) == 21 and graph[0] == 63 + 16
        assert sum((byte - 63).bit_count() for byte in graph[1:]) == 60


def marked_cross_cost(order, edges, size, unique):
    cost = cost_floor(order, edges, size, unique)
    if size == 2 and (order, edges) == (18, 50):
        return max(4, cost)
    if size == 2 and (order == 19 and edges <= 60 or (order, edges) == (20, 69)):
        return max(5, cost)
    return cost


def group_options(order, edges, size):
    shared_lows = order - 12
    roles = []
    if size <= 4 and 4 - size <= shared_lows:
        roles.append((0, 0, 8))
    if 5 - size <= shared_lows:
        roles.extend((1, cross, cap) for cross, cap in enumerate((5, 2, 0)))
    for high, cross, cap in roles:
        for unique, base_link in enumerate(LINK_CAP[size]):
            link = min(cap, base_link)
            if unique <= link:
                cost = marked_cross_cost(order, edges, size, unique)
                possibly_full = int(size == 4 and unique == 0 and link == 2)
                yield high, cross, unique, cost, possibly_full, link


def feasible(order, edges, groups):
    budget = 13 * order - 2 * edges
    # Record the best link capacity for each set of group totals. Eight is
    # the least crossing count required from the five high anchors.
    states = {(0, 0, 0, 0, 0): 0}
    for index, size in enumerate(groups):
        choices = tuple(group_options(order, edges, size))
        updated = {}
        for (high, cross, unique, cost, full), links in states.items():
            for dh, dk, dq, dc, df, dl in choices:
                new_high = high + dh
                new_cost = cost + dc
                if new_high > 5 or new_high + 8 - index < 5 or new_cost + order > budget:
                    continue
                key = (new_high, min(8, cross + dk), unique + dq, new_cost, full + df)
                updated[key] = max(updated.get(key, -1), links + dl)
        states = updated

    for (high, cross, unique, cost, full), links in states.items():
        if high != 5 or cross != 8:
            continue
        contact_floor = max(order, 2 * order - unique)
        extra_cost = max(0, 2 * order - unique - links + full)
        if contact_floor <= links and contact_floor + cost + extra_cost <= budget:
            yield unique, links, contact_floor, cost, full, extra_cost


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogues", type=Path, help="directory with pinned r44_15.g6 and r44_16.g6")
    args = parser.parse_args()
    check_density_inputs(args.catalogues)
    states = budget_states(upper=51, contact_savings=nine_contact_savings)
    count = 0
    for (order, edges), profiles in sorted(states.items()):
        for profile in profiles:
            if profile.bare_sum == 51:
                count += 1
                witness = next(feasible(order, edges, profile.groups), None)
                assert witness is None, (order, edges, profile.groups, witness)
    assert count == 199
    print(f"Excluded every marked assignment across {count} effective-51 profiles.")


if __name__ == "__main__":
    main()
