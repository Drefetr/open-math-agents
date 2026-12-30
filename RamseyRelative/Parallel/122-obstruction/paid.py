"""Paid repairs for Rise. Python 3.10+, standard library, assertions on."""
from itertools import combinations, product

from rise import build
from test_guard import F, GROUPS, GUARD, independent, mask, members, safe
from check import edge, subsets
from mixed import output
from witnesses import audit


def patterns(g, block):
    """Exhaust the possible sets of parts met by site 0 in one block."""
    points = [next(members(part)) for part in sum(block, [])]
    adj = [sum(mask(j) for j, y in enumerate(points) if g[x] & mask(y))
           for x in points]
    columns = [(j, j+5, j+10) for j in range(5)]
    omissions = [mask(*p) for p in product(*columns)]
    failed = []
    count = 0
    for row in subsets(32767):
        if any(row & mask(*col) == mask(*col) for col in columns):
            continue
        count += 1
        # Local isolates must be omitted. Other retained points must
        # be independent in the row. Outside witnesses can only help.
        bare = sum(mask(i) for i in members(row) if not adj[i] & row)
        if not any(not bare & ~omit and independent(adj, row & ~omit)
                   for omit in omissions):
            failed.append(row)
    assert count == 7**5 and failed == [(1 << 10)-1]
    print("column patterns", count, "unique obstruction", list(members(failed[0])))


def add_paid(base, block, site):
    """One representative in each end part, plus two bare ties for site 0."""
    out = base.copy()
    ends = [next(members(part)) for part in block[0]+block[1]]
    for i in ends:
        edge(out, site, i)
    if site == 0:
        edge(out, 1, next(members(block[2][0])))
        edge(out, 3, ends[0])
    return out, mask(*ends)


def check(t, weights, first=False):
    g, A, B, H, Q, blocks = build(t, weights)
    V = (1 << len(g))-1
    D = V ^ 32767
    C = t+8+10*sum(weights)
    heavy = int(weights[1] > weights[0])
    block = blocks[heavy]
    if first:
        patterns(g, block)
    before, retained = audit(g, V), audit(g, D)
    all_ends = sum(sum(parts[0]+parts[1]) for parts in blocks)
    equality = H | B | all_ends | mask(12, 13, 14)
    assert equality.bit_count() == C
    # Loss forced by the paid site or by the two bare ties.
    for omit in product(*zip(*block)):
        full = sum(sum(row) for row in block) ^ sum(omit)
        reps = sum(part & -part for part in block[0]+block[1])
        assert not independent(g, full & reps)
        assert full & ((block[0][0] & -block[0][0]) | (block[2][0] & -block[2][0]))
    # Compare losses with the possible bonuses r,d,z,s_x. A tight
    # selection omitting even one point from full heavy capacity fails.
    for extras in subsets(mask(16, 17, 18, 20)):
        costs = [wt if extras & mask(17, 18, special) else 0
                 for wt, special in zip(weights, (16, 20))]
        assert sum(costs) >= extras.bit_count()
        costs[heavy] = max(costs[heavy], 1)
        assert sum(costs) > extras.bit_count()

    lists = [I for I in subsets(32767) if independent(F, I)]
    assert len(lists) == 366
    for sites in (mask(0, 6, 12, 14), mask(1, 3, 6, 12)):
        assert sites in lists
        assert all(F[i] & GROUPS[1] and F[i] & GROUPS[2] for i in members(sites))
    for arm1, arm2 in product((A, A | mask(19)), (B, B | mask(20))):
        base = output(g, D, [arm1, arm2, H, Q], GUARD)
        guards = [arm2 | Q, arm1 | H | Q, 0, 0, H, 0]
        for site in (0, 6):
            out, reps = add_paid(base, block, site)
            marked = {(i, j) for i in range(15) for j in members(out[i])
                      if out[i] & out[j]}
            pay = {(site, j) for j in members(reps)}
            if site == 6:
                pay |= {(site, j) for j in list(members(A))[:3]}
            assert marked == pay
            for _, j in pay:
                root = 6 if reps & mask(j) else 1
                assert g[root] & mask(j) and g[root] & g[j]
            for x, y in combinations(members(D), 2):
                if g[x] & mask(y):
                    assert bool(out[x] & out[y]) == bool(g[x] & g[y] & D)
            after = audit(out, V)
            assert after == retained + len(pay) < before
            assert safe(out, V, equality)
            for I in lists:
                k = I.bit_count()
                assert k <= 6
                if k >= 5:
                    assert I & GROUPS[2] and I & GROUPS[3]
                if I & mask(site) or (site == 0 and I & mask(1, 3) == mask(1, 3)):
                    continue
                missed = 0
                for i in members(I):
                    missed |= base[i] & D
                assert k <= sum(not guard & ~missed for guard in guards)
    print("t", t, "weights", weights, "4 enlargements, cap", C,
          "marks", before, "to", retained+10, "or", retained+13)


if __name__ == "__main__":
    check(5, (7, 6), True)
    check(5, (1, 12))
    check(6, (12, 1))
    check(7, (7, 7))
