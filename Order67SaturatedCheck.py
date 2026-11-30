"""Check the strengthened nine-anchor packing bound at order 67."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

from Order67PackingCheck import (
    CATALOGUE_SHA256,
    EDGE_FLOOR,
    Profile,
    cheap_cost,
    eligible_limit,
    read_catalogue,
    refined_cost,
)
from Order67ThreeHighCheck import check_hash


@cache
def group_cost(z, e, p):
    if p == 5:
        return max(z, 2 * z - 10)
    return refined_cost(z, e, p)


def coarse_cost(z, p):
    return max(z, 2 * z - 10) if p == 5 else cheap_cost(z, p)


def budget_states():
    profiles = list(combinations_with_replacement(range(6), 9))
    states = defaultdict(list)
    for effective in range(44, 48):
        for z in range(58 - effective, 25):
            covered = 58 - z
            for groups in profiles:
                private = sum(groups)
                if private != 2 * covered - effective or private > covered:
                    continue
                unsaturated = [p for p in groups if p < 5]
                unique_cap = 2 * len(unsaturated)
                excess_contacts = max(0, z - unique_cap)
                cost_floor = sum(coarse_cost(z, p) for p in groups)
                ceiling = (12 * z - cost_floor - excess_contacts) // 2
                for e in range(EDGE_FLOOR[z], ceiling + 1):
                    slack = 12 * z - 2 * e - sum(group_cost(z, e, p) for p in groups)
                    if slack >= excess_contacts:
                        states[z, e].append(Profile(effective, groups, slack, unique_cap,
                                                    min(unsaturated, default=25)))
    return states


def low_nine_possible(ordinary_exceptions=4):
    """Test maximal low nine-sets with the specified ordinary uniqueness allowance."""
    profiles = list(combinations_with_replacement(range(6), 9))
    for z in range(13, 25):
        minimum_private = 2 * (58 - z) - 45
        for groups in profiles:
            if sum(groups) < minimum_private:
                continue
            unique_cap = 2 * sum(p < 5 for p in groups) + ordinary_exceptions
            deficit = max(0, z - unique_cap)
            cost_floor = sum(coarse_cost(z, p) for p in groups)
            ceiling = (12 * z - cost_floor - deficit) // 2
            for e in range(EDGE_FLOOR[z], ceiling + 1):
                if 2 * e + deficit + sum(group_cost(z, e, p) for p in groups) <= 12 * z:
                    return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, help="McKay's r45extreme.tar.gz")
    args = parser.parse_args()
    check_hash(args.catalogue, CATALOGUE_SHA256)
    states = budget_states()
    counts = Counter((p.bare_sum, z, e) for (z, e), profiles in states.items() for p in profiles)
    assert counts == {(47, 16, 32): 1, (47, 16, 33): 1, (47, 17, 41): 1, (47, 19, 57): 1}
    print("Effective budgets 44 through 46 are infeasible by arithmetic.")
    rows = read_catalogue(args.catalogue, states.keys())
    assert {key: len(graphs) for key, graphs in rows.items()} == {
        (16, 32): 1, (16, 33): 2, (17, 41): 5, (19, 57): 1,
    }
    for (z, e), [profile] in sorted(states.items()):
        eligible = eligible_limit(rows[z, e], profile.eligible_degree)
        required = z - profile.slack
        assert eligible == 0
        assert required > min(profile.unique_limit, eligible + 13)
        print((z, e), profile.groups, "required unique", required,
              "eligible", eligible, "survives 13 exceptions", False)
    print("Effective budget 47 excluded for residual maximizers avoiding up to 13 vertices.")
    assert not low_nine_possible()
    print("A maximal low nine-set with four ordinary exceptions is infeasible by arithmetic.")


if __name__ == "__main__":
    main()
