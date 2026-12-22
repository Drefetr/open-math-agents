"""Replay the ten-anchor packing exclusion for four high vertices at order 67."""

from itertools import combinations_with_replacement

from Order67PackingCheck import RAMSEY


def residual_edge_floor(z):
    small_part, large_parts = divmod(z, 3)
    turan = 3 * small_part * (small_part - 1) // 2 + large_parts * small_part
    # Equality forces a balanced union of three cliques, one of size at least four.
    if small_part + (large_parts > 0) >= 4:
        turan += 1
    degree = (z * max(0, z - RAMSEY[3]) + 1) // 2
    # The stronger bounds at orders 12 and 13 follow from the degree argument in the proof.
    return max(turan, degree, {12: 23, 13: 30}.get(z, 0))


def private_group_cost(z, p):
    if p == 0:
        return 0
    if p == 4:
        return max(z, 2 * z - 8)
    return max(0, z + 1 - RAMSEY[5 - p])


def largest_ten_set_slack(budget=58, unique_caps=(2, 2, 2, 2, 0)):
    """Return the largest slack and its first profile within the effective budget."""
    largest = None
    witness = None
    for z in range(RAMSEY[4]):
        covered = 57 - z
        edges = residual_edge_floor(z)
        for groups in combinations_with_replacement(range(5), 10):
            private = sum(groups)
            effective = 2 * covered - private
            if private > covered or effective > budget:
                continue
            unique_limit = sum(unique_caps[size] for size in groups)
            cost = sum(private_group_cost(z, p) for p in groups)
            slack = 12 * z - 2 * edges - cost - max(0, z - unique_limit)
            if largest is None or slack > largest:
                largest = slack
                witness = (effective, z, edges, groups)
    return largest, witness


def main():
    slack, witness = largest_ten_set_slack()
    assert slack == -1 and witness == (58, 14, 35, (1, *([3] * 9)))
    print("Largest slack:", slack, "at", witness)
    print("Every maximum ten-set has effective bare sum at least 59.")


if __name__ == "__main__":
    main()
