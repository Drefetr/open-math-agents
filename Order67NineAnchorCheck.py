"""Exclude effective bare sum 50 using joint ordinary-link caps and cross costs."""

from itertools import product

from Order67PackingCheck import RAMSEY
from Order67SaturatedCheck import budget_states, group_cost
from Order67SixHighCheck import nine_contact_savings


LINK_CAP = ((17, 14, 10), (13, 9, 7), (8, 6, 4), (5, 3, 2), (2, 1), (0,))


def cost_floor(z, e, size, unique):
    cost = group_cost(z, e, size)
    if size == 2 and z == 19 and e <= 58:
        cost = max(cost, 4)
    elif size == 2 and z == 20 and e <= 68:
        cost = max(cost, 4)
    if unique:
        needed = 6 - size
        untouched = needed + RAMSEY[needed - 1] - 1
        if needed == 3 and unique == 2:
            untouched = 5
        cost = max(cost, z - untouched)
    return cost


def feasible(z, e, sizes):
    link_caps = [LINK_CAP[size] for size in sizes]
    cost_floors = [[cost_floor(z, e, size, q) for q in range(len(cap))]
                   for size, cap in zip(sizes, link_caps)]
    for unique in product(*(range(len(cap)) for cap in link_caps)):
        minimum_contacts = max(z, 2 * z - sum(unique))
        maximum_contacts = sum(cap[q] for cap, q in zip(link_caps, unique))
        if minimum_contacts > maximum_contacts:
            continue
        cross_edges = sum(cost[q] for cost, q in zip(cost_floors, unique))
        if 2 * e + minimum_contacts + cross_edges <= 13 * z:
            yield unique


def main():
    profiles = budget_states(upper=50, contact_savings=nine_contact_savings)
    count = 0
    for (z, e), ps in sorted(profiles.items()):
        for profile in ps:
            if profile.bare_sum != 50:
                continue
            count += 1
            survivor = next(feasible(z, e, profile.groups), None)
            assert survivor is None, (z, e, profile, survivor)
    assert count == 23
    print(f"Checked {count} effective-50 profiles. No ordinary-contact assignment survives.")


if __name__ == "__main__":
    main()
