"""Replay the packing bounds for the six-high case."""

import argparse
from pathlib import Path

from Order67FiveHighCheck import eleven_anchor_rows
from Order67FourHighCheck import largest_ten_set_slack
from Order67PackingCheck import CATALOGUE_SHA256, RAMSEY, graph6_neighbors, read_catalogue
from Order67SaturatedCheck import budget_states, low_nine_possible
from Order67ThreeHighCheck import check_hash


def check_nine():
    # The extra group contact cancels any ordinary uniqueness benefit at size four.
    assert not budget_states(upper=48, unique_caps=(2, 2, 2, 2, 0, 0))
    print("Nine anchors require effective sum at least 49 without a residual maximizer.")


def contact_savings(z, needed, base_cost):
    """Maximum credit for unique contacts after paying the extra cross-edge cost."""
    if needed == 1:
        return 0
    single_limit = needed + RAMSEY[needed - 1] - 1
    single_credit = 1 - max(0, z - single_limit - base_cost)
    if needed == 2:
        return max(0, single_credit)
    pair_limit = 5 if needed == 3 else single_limit
    pair_credit = 2 - max(0, z - pair_limit - base_cost)
    return max(0, single_credit, pair_credit)


def nine_contact_savings(z, size, base_cost):
    return contact_savings(z, 6 - size, base_cost)


def check_nine_equality(archive):
    rows = budget_states(upper=49, contact_savings=nine_contact_savings)
    assert rows.keys() == {(16, 32)}
    [profile] = rows[16, 32]
    assert profile.bare_sum == 49 and profile.groups == (3, *([4] * 8))
    assert profile.slack == 16 and profile.unique_limit == 0

    check_hash(archive, CATALOGUE_SHA256)
    catalogue = read_catalogue(archive, rows.keys(), summarize=graph6_neighbors)
    [graph] = catalogue[16, 32]
    assert all(neighbors.bit_count() == 4 for neighbors in graph)
    reached = {0}
    frontier = [0]
    while frontier:
        vertex = frontier.pop()
        new = {v for v in range(16) if graph[vertex] & (1 << v)} - reached
        reached.update(new)
        frontier.extend(new)
    # The other eight vertices cannot split into components of minimum size five.
    assert len(reached) == 8
    print("Sole effective-49 profile verified: two 4-regular components of order eight.")


def check_eleven():
    assert not eleven_anchor_rows(unique_caps=(2, 2, 0, 0))
    print("Every maximum eleven-set has effective bare sum at least 71.")


def check_ten():
    slack, witness = largest_ten_set_slack(budget=59, unique_caps=(2, 2, 2, 0, 0))
    assert slack == -3
    print("Largest ten-anchor slack:", slack, "at", witness)
    print("Every maximal ten-set with clique ordinary private fibers has effective sum at least 60.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="McKay's r45extreme.tar.gz")
    args = parser.parse_args()
    check_eleven()
    check_ten()
    assert not low_nine_possible(ordinary_exceptions=6)
    print("A maximal low nine-set with six ordinary exceptions is infeasible.")
    assert not low_nine_possible(ordinary_exceptions=7, unseen_highs=7)
    print("A maximum low nine-set with seven high exceptions is infeasible.")
    check_nine()
    check_nine_equality(args.archive)


if __name__ == "__main__":
    main()
