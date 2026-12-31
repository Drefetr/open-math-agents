"""Finite checks for GuardProfile.md. Use assertions."""
from itertools import product, permutations
from cut_rewiring import edge, safe
from marked_depth import nb, marks


def nested():
    # States count contacts in four symmetric initial blocks.
    # Prices 1,2 and the top price 3. The general proof uses larger blocks.
    m, p = 6, 3
    states = list(product(range(m+1), repeat=4))

    def hit(n, b, j):
        return max(0, j+b-n)

    def price(row):
        low = sum(hit(m, p, i) for i in row)
        middle = 1+sum(hit(2*m, p, sum(row[i:i+2])) for i in (0, 2))
        last = 2+min(hit(m, 1, i) for i in row)
        return min(sum(row), low, middle, last)

    prices = {s: price(s) for s in states}
    assert prices[(m,)*4] == p
    assert prices[(m, 0, 0, 0)] == 1
    assert prices[(m, m, 0, 0)] == 2
    # Unbounded packing by recursion on remaining component capacities.
    memo = {}
    def pack(cap):
        key = tuple(sorted(tuple(sorted(cap[i:i+2])) for i in (0, 2)))
        if key in memo:
            return memo[key]
        ans = [0]*4
        for row in product(*(range(x+1) for x in cap)):
            t = prices[row]
            if not t:
                continue
            left = tuple(x-y for x, y in zip(cap, row))
            sub = pack(left)
            for j in range(t):
                ans[j] = max(ans[j], 1+sub[j])
            ans[3] = max(ans[3], t+sub[3])
        memo[key] = ans
        return ans
    optimum = pack((m,)*4)
    assert optimum == [4, 2, 1, 4]
    return optimum


def low_reservations():
    # Two copies of an edge with guard depths 1 and 2.
    v = set(range(4))
    e = {edge(0, 1), edge(2, 3)}
    depth = [1, 1, 2, 2]
    count = 0
    for j in range(1, 4):
        for sites in safe(v, e):
            if any(depth[i] >= j for i in sites):
                continue
            for forced in safe(v, e):
                low = {i for i in forced if depth[i] < j}
                for i in sites:
                    assert nb(e, i) & forced == nb(e, i) & low
                count += 1
    return count


def exterior():
    # Both adjacent sites charged for 0, only the first permanently sees 0.
    old = set(range(6))
    a = {0, 1, 2}
    g = {edge(0, 3), edge(1, 4), edge(2, 5)}
    sites = {6, 7, 8}
    q = {edge(6, 7), edge(7, 8)}
    guards = {6: {0}, 7: {3}, 8: {4}}
    charge = {i: a & (row | set().union(*(nb(g, w) for w in row)))
              for i, row in guards.items()}
    assert 0 in charge[6] & charge[7]
    choices = []
    for v in sorted(a):
        blocked = {i for i in sites if v in charge[i]}
        forbidden = blocked | set().union(*(nb(q, i) for i in blocked))
        choices.append({frozenset(edge(i, v) for i in sites-forbidden
                                  if all(order.index(i) < order.index(j)
                                         for j in nb(q, i)))
                        for order in permutations(sites)})
    for additions in product(*choices):
        f = g | q | {edge(i, v) for i in sites for v in guards[i]}
        f = f.union(*additions)
        assert not marks(old | sites, f)
        assert all(guards[i] <= nb(f, i) for i in sites)


def tail_budget():
    # The record budget counts each depth only when t < j.
    for j in range(2, 24):
        for h in range(1, j):
            assert sum(t < j for t in range(h, 24)) == j-h


if __name__ == '__main__':
    print('Packing profile and best joint price:', nested())
    print('Reservation comparisons:', low_reservations())
    tail_budget()
    exterior()
    print('Exterior charges and cumulative budgets passed')
