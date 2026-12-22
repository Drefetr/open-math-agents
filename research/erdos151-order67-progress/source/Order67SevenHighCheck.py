"""Replay the strengthened ten- and eleven-anchor bounds at order 67."""

from itertools import combinations_with_replacement

from Order67FiveHighCheck import eleven_private_group_cost, eleven_residual_edge_floor
from Order67FourHighCheck import private_group_cost, residual_edge_floor
from Order67PackingCheck import RAMSEY
from Order67SaturatedCheck import low_nine_possible
from Order67SixHighCheck import contact_savings


def rows(anchors, cutoff, floor, group_cost):
    profiles = list(combinations_with_replacement(range(15 - anchors), anchors))
    survivors = set()
    for z in range(RAMSEY[14 - anchors]):
        covered = 67 - anchors - z
        for groups in profiles:
            private = sum(groups)
            effective = 2 * covered - private
            if private > covered or effective > cutoff:
                continue
            base_costs = [group_cost(z, size) for size in groups]
            ceiling = (12 * z - sum(base_costs)) // 2
            for edges in range(floor(z), ceiling + 1):
                costs = base_costs
                if anchors == 11 and (z, edges) == (6, 6):
                    # Two disjoint triangles have no perfect matching.
                    costs = [7 if size == 3 else cost for size, cost in zip(groups, costs)]
                credit = sum(contact_savings(z, 15 - anchors - size, cost)
                             for size, cost in zip(groups, costs))
                slack = 12 * z - 2 * edges - sum(costs) - max(0, z - credit)
                if slack >= 0:
                    survivors.add((effective, z, edges, groups, credit, slack))
    return survivors


def main():
    def ten_floor(z):
        return max(residual_edge_floor(z), {11: 19, 12: 24, 14: 38}.get(z, 0))

    ten_rows = rows(10, 61, ten_floor, private_group_cost)
    assert ten_rows
    for _, z, _, groups, _, _ in ten_rows:
        # Each anchor link is triangle-free. Its independent sets are limited
        # by the number of private vertices available to extend the anchors.
        incident_cap = sum((13, 8, 5, 2, 0)[size] for size in groups)
        unique_cap = sum((2, 2, 2, 1, 0)[size] for size in groups)
        assert incident_cap < max(z, 2 * z - unique_cap)
    print("Ten-anchor profiles excluded by the ordinary incidence caps:", len(ten_rows))
    eleven_rows = rows(11, 71, eleven_residual_edge_floor, eleven_private_group_cost)
    assert eleven_rows == {(71, 6, 7, (1, 1, *([3] * 9)), 2, 0)}
    print("Eleven anchors:", next(iter(eleven_rows)))
    print("The written proof excludes the eleven-anchor residual row.")
    for highs in (8, 9, 10):
        assert not low_nine_possible(ordinary_exceptions=highs, unseen_highs=highs)
        print(f"A maximum low nine-set with {highs} high exceptions is infeasible.")


if __name__ == "__main__":
    main()
