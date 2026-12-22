"""Replay the effective-51 exclusions for maximal nine-sets at order 67."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import tarfile

from Order67MarkedNineCheck import check_density_inputs, marked_cross_cost
from Order67NineAnchorCheck import LINK_CAP
from Order67PackingCheck import CATALOGUE_SHA256, graph6_neighbors
from Order67SaturatedCheck import budget_states
from Order67SixHighCheck import nine_contact_savings
from Order67TenAnchorCheck import check_catalogue
from Order67ThreeHighCheck import check_hash


ARCHIVE_COUNTS = {
    (17, 41): 5,
    (17, 42): 226,
    (18, 50): 326,
    (18, 51): 29160,
    (19, 57): 1,
    (19, 58): 1,
    (20, 68): 2016,
    (21, 77): 83,
    (22, 88): 3,
}
OTHER_ROWS = {(19, 59), (20, 71)}


@dataclass(frozen=True)
class Assignment:
    uniques: tuple[int, ...]
    cross_costs: tuple[int, ...]
    slack: int


def group_cost(order, edges, size, unique):
    cost = marked_cross_cost(order, edges, size, unique)
    if size != 2:
        return cost
    if order == 18 and edges <= 52:
        return max(cost, 4)
    if ((order == 19 and edges <= 61) or (order == 20 and edges <= 70)
            or (order == 21 and edges <= 79)):
        return max(cost, 5)
    return cost


def assignments(order, edges, sizes):
    counts = Counter(sizes)
    # Equal-size private groups can be permuted in all the arithmetic constraints.
    choices = (combinations_with_replacement(range(len(caps)), counts[size])
               for size, caps in enumerate(LINK_CAP))
    for blocks in product(*choices):
        uniques = tuple(unique for block in blocks for unique in block)
        total_unique = sum(uniques)
        if total_unique > order:
            continue
        caps = tuple(min(LINK_CAP[size][unique], order - total_unique + unique)
                     for size, unique in zip(sizes, uniques))
        total_cap = sum(caps)
        contact_floor = 2 * order - total_unique
        if contact_floor > total_cap:
            continue
        if any(order - unique > total_cap - cap for unique, cap in zip(uniques, caps)):
            continue
        costs = tuple(group_cost(order, edges, size, unique)
                      for size, unique in zip(sizes, uniques))
        pairs = sum(size == 4 and cap == 2 and cost == order - 3
                    for size, cap, cost in zip(sizes, caps, costs))
        extra = max(0, contact_floor - total_cap + pairs)
        slack = 13 * order - 2 * edges - contact_floor - sum(costs) - extra
        if slack >= 0:
            yield Assignment(uniques, costs, slack)


def numerical_profiles():
    rows = defaultdict(list)
    count = 0
    profiles = budget_states(upper=51, contact_savings=nine_contact_savings)
    for (order, edges), profiles_at_row in profiles.items():
        for profile in profiles_at_row:
            if profile.bare_sum != 51:
                continue
            count += 1
            options = tuple(assignments(order, edges, profile.groups))
            if options:
                rows[order, edges].append((profile.groups, options))
    assert count == 199
    assert sum(map(len, rows.values())) == 36
    assert set(rows) == ARCHIVE_COUNTS.keys() | OTHER_ROWS
    return rows


def independent_masks(adj, size, available):
    if size == 0:
        yield 0
        return
    while available.bit_count() >= size:
        first = available & -available
        available ^= first
        for rest in independent_masks(adj, size - 1, available & ~adj[first.bit_length() - 1]):
            yield first | rest


def contains_four_clique(adj):
    universe = (1 << len(adj)) - 1
    complement = [universe & ~(mask | (1 << v)) for v, mask in enumerate(adj)]
    return bool(next(independent_masks(complement, 4, universe), 0))


def possible_unique_count(adj):
    """Every forced edge requires an ordinary common anchor of its endpoints."""
    universe = (1 << len(adj)) - 1
    forced = [0] * len(adj)
    for u, v in combinations(range(len(adj)), 2):
        if not adj[u] & (1 << v) or not adj[u] & adj[v]:
            continue
        common_nonneighbors = universe & ~(adj[u] | adj[v])
        if next(independent_masks(adj, 3, common_nonneighbors), 0):
            forced[u] |= 1 << v
            forced[v] |= 1 << u
    # Two adjacent forced neighbors of a unique vertex would make a
    # triangle together with it inside its sole anchor's link.
    return sum(all(not (mask & adj[v]) for v in range(len(adj)) if mask & (1 << v))
               for mask in forced)


def deletion_floor(adj):
    """Minimum vertex-deletion count that makes independence at most three."""
    universe = (1 << len(adj)) - 1
    quads = tuple(independent_masks(adj, 4, universe))

    @cache
    def can_hit_all(chosen, remaining):
        missed = next((quad for quad in quads if not chosen & quad), 0)
        if not missed:
            return True
        if remaining == 0:
            return False
        while missed:
            add = missed & -missed
            missed ^= add
            if can_hit_all(chosen | add, remaining - 1):
                return True
        return False

    for count in range(len(adj) + 1):
        if can_hit_all(0, count):
            return count
    raise AssertionError("Deleting every vertex must hit every independent four-set.")


def archive_check(archive, rows):
    check_hash(archive, CATALOGUE_SHA256)
    names = {f"r45extreme/r45{order}.{edges}.g6": (order, edges)
             for order, edges in rows}
    found = {}
    order_nineteen = None
    with tarfile.open(archive, mode="r|gz") as data:
        for member in data:
            if member.name not in names:
                continue
            order, edges = key = names[member.name]
            profiles = rows[key]
            unique_threshold = min(
                (sum(option.uniques) for sizes, options in profiles if 2 in sizes for option in options),
                default=order + 1,
            )
            stats = Counter()
            for row in data.extractfile(member).read().splitlines():
                adj = graph6_neighbors(row, order, edges)
                if key == (19, 58):
                    assert order_nineteen is None
                    order_nineteen = adj
                unique_cap = possible_unique_count(adj)
                deletion = deletion_floor(adj) if unique_cap >= unique_threshold else 0
                stats[unique_cap, deletion] += 1
            for (unique_cap, deletion), (sizes, options) in product(stats, profiles):
                for option in options:
                    if sum(option.uniques) > unique_cap:
                        continue
                    extra_cost = sum(max(0, deletion - cost)
                                     for size, cost in zip(sizes, option.cross_costs) if size == 2)
                    assert extra_cost > option.slack, (key, sizes, option, unique_cap, deletion)
            found[key] = sum(stats.values())
            print(f"Excluded {len(profiles)} profiles at {key} across {found[key]} graphs.")
    assert found == ARCHIVE_COUNTS
    assert order_nineteen is not None
    return order_nineteen


def check_order_nineteen(profiles, previous):
    # An unforced internally nonbare edge can be deleted. Any new
    # independent five-set would be its endpoints and an independent
    # triple in their common nonneighbors, making the edge forced.
    assert len(profiles) == 1
    sizes, options = profiles[0]
    assert sizes == (1,) * 3 + (4,) * 6
    assert min(sum(q for p, q in zip(sizes, option.uniques) if p == 4) for option in options) == 4
    counts = Counter()
    for u, v in combinations(range(19), 2):
        if previous[u] & (1 << v):
            continue
        adj = previous.copy()
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        if contains_four_clique(adj):
            counts["contains K4"] += 1
        else:
            assert possible_unique_count(adj) == 0
            counts["no ordinary-unique candidates"] += 1
    assert counts == {"contains K4": 57, "no ordinary-unique candidates": 56}
    print(f"Checked (19,59) one-edge additions to the unique (19,58) graph: {dict(counts)}")


def check_order_twenty(profiles, catalogues):
    assert len(profiles) == 2
    for sizes, options in profiles:
        for option in options:
            assert option.slack == 0
            assert all(cost == 3 for size, cost in zip(sizes, option.cross_costs) if size == 2)

    # The forced edge test applies to the disjoint union of the only
    # admissible 17-vertex component and the outside triangle.
    valid_extensions = 0
    for row in (catalogues / "r44_16.g6").read_bytes().splitlines():
        adj = graph6_neighbors(row, 16, 60)
        degrees = [mask.bit_count() for mask in adj]
        if not all(degree in (7, 8) for degree in degrees):
            continue
        adjacent_to_new = sum(1 << v for v, degree in enumerate(degrees) if degree == 7)
        if adjacent_to_new.bit_count() != 8:
            continue
        extension = [mask | ((degree == 7) << 16) for degree, mask in zip(degrees, adj)]
        extension.append(adjacent_to_new)
        if contains_four_clique(extension) or next(independent_masks(extension, 4, (1 << 17) - 1), 0):
            continue
        valid_extensions += 1
        extension += [(1 << 18) | (1 << 19), (1 << 17) | (1 << 19), (1 << 17) | (1 << 18)]
        assert possible_unique_count(extension) == 0
    assert valid_extensions == 1
    remaining = [(sizes, option) for sizes, options in profiles for option in options
                 if sum(option.uniques) == 0]
    assert len(remaining) == 1
    sizes, option = remaining[0]
    assert sizes == (2,) * 5 + (3,) + (4,) * 3
    assert option.cross_costs == (3,) * 5 + (12,) + (17,) * 3
    print(f"Checked (20,71) 17-vertex component. The zero-unique profile is {sizes}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="McKay's pinned r45extreme.tar.gz")
    parser.add_argument("catalogues", type=Path, help="directory with the pinned size-14 through size-16 files")
    args = parser.parse_args()
    assert check_catalogue(args.catalogues, 14) == 41
    check_density_inputs(args.catalogues)
    rows = numerical_profiles()
    previous = archive_check(args.archive, rows)
    check_order_nineteen(rows[19, 59], previous)
    check_order_twenty(rows[20, 71], args.catalogues)
    print("Replay passed. The two non-archive closures use the accompanying graph arguments.")


if __name__ == "__main__":
    main()
