"""Replay the short low-independence arithmetic at fifteen highs."""

from itertools import combinations_with_replacement
from math import comb

from Order67SaturatedCheck import EDGE_FLOOR, coarse_cost, group_cost, low_nine_possible


def low_ten_costs():
    ramsey = {1: 1, 2: 4, 3: 9, 4: 18}
    profiles = tuple(combinations_with_replacement(range(5), 10))
    output = []
    for z in range(12, 18):
        size, rem = divmod(z, 3)
        turan = (3-rem)*comb(size, 2)+rem*comb(size+1, 2)+1
        edges = max((z*(z-9)+1)//2, turan)
        groups = (
            sum(max(0, z+1-ramsey[5-p]) for p in row if p)
            for row in profiles if 64-2*z <= sum(row) <= 57-z
        )
        output.append(2*edges+min(groups))
    return tuple(output)


def near_low_nine(missed):
    output = []
    profiles = tuple(combinations_with_replacement(range(6), 9))
    for z in range(max(13, missed), 25):
        budget = 12 * z + missed
        for row in profiles:
            if not 71 - 2 * z <= sum(row) <= 58 - z:
                continue
            # At most 15-missed high residuals can be ordinarily unique.
            # Combining this with the unseen vertices gives the deficit below.
            deficit = max(0, z-15-2*sum(p<5 for p in row))
            upper = (budget-deficit-sum(coarse_cost(z,p) for p in row))//2
            for edges in range(EDGE_FLOOR[z], upper+1):
                need = 2*edges+deficit+sum(group_cost(z,edges,p) for p in row)
                if need <= budget:
                    output.append((z,edges,row,budget-need))
    return output


def main():
    costs = low_ten_costs()
    assert costs==(158,174,193,210,232,252)
    assert all(cost>13*z for z,cost in enumerate(costs,12))
    assert not low_nine_possible(ordinary_exceptions=15, unseen_highs=11)
    profile = (2,3,4,4,4,4,4,4,4)
    assert near_low_nine(12)==[(19,57,profile,0)]
    assert near_low_nine(13)==[(19,57,profile,1)]
    print(costs)
    print('Verified the two low-nine residual profiles.')


if __name__ == '__main__':
    main()
