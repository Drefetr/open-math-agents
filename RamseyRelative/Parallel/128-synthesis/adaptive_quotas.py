"""Exact checks of the finite adaptive-quota argument."""
from fractions import Fraction as Q
from itertools import product
from ordered_options import V, F, opts, safe, subsets

menus = opts + [({0, 1}, {0, 1, 4}, 1), ({1, 2}, {1, 2, 3}, 1)]
ids = range(len(menus))
cost = [len(d) for _, d, _ in menus]
size = [k for _, _, k in menus]
safe_sets = [s for s in subsets(V) if safe(s, F)]


def rounded(x):
    fractional = [i for i in ids if x[i] % 1]
    if not fractional:
        yield Q(1), x
        return
    i = fractional[0]
    step = {i: Q(1, cost[i])}
    if len(fractional) > 1:
        j = fractional[1]
        step[j] = -Q(1, cost[j])
    limits = []
    for sign in (-1, 1):
        limits.append(min(((1-x[t] % 1) if sign*v > 0 else x[t] % 1)
                          / abs(v) for t, v in step.items()))
    left, right = limits
    for delta, mass in ((-left, right), (right, left)):
        y = x.copy()
        for t, v in step.items():
            y[t] += delta*v
        for prob, output in rounded(y):
            yield prob*mass/(left+right), output


def full_law():
    # Uniform on opposite square pairs times uniform on triangle pairs.
    support = [s for s in safe_sets if len(s) == 4]
    p = {x: Q(sum(x in s for s in support), len(support)) for x in V}
    def price(s):
        return sum(1/p[x] for x in s)
    assert max(map(price, safe_sets)) == len(V)
    for b, d, k in menus:
        assert sum(p[x] for x in b) >= Q(k*k, len(d))
        for t in safe_sets:
            if t & d:
                continue
            assert any(len(a) == k and safe(t | a, F) for a in subsets(b))
        for s in support:
            for a in subsets(b):
                if len(a) == k and safe((s-d) | a, F):
                    assert price(a) <= price(s & d)


def trial(budget, h):
    u = {x: sum(h[i] for i in ids if x in menus[i][0]) for x in V}
    region = {x for x in V if u[x]}
    denom = [len(d & region)+Q(len(region)*len(d), budget) for _, d, _ in menus]
    target = sum(h[i]*size[i]**2/denom[i] for i in ids)
    rates = [h[i]*(size[i]/denom[i])**2 for i in ids]
    scale = budget/sum(cost[i]*rates[i] for i in ids)
    l = [v*scale for v in rates]
    law = list(rounded(l))
    assert sum(p for p, _ in law) == 1
    for i in ids:
        assert sum(p*m[i] for p, m in law) == l[i]
        for j in ids:
            assert sum(p*m[i]*m[j] for p, m in law) <= l[i]*l[j]+(i == j)*l[i]
    q = {x: sum(l[i] for i in ids if x in menus[i][1]) for x in V}
    expected = volume = Q(0)
    for probability, m in law:
        assert sum(cost[i]*m[i] for i in ids) <= budget-1+max(cost)
        n = {x: sum(m[i] for i in ids if x in menus[i][1]) for x in V}
        paid = {x for x in V if n[x]}
        active = [i for i in ids if m[i]]
        gain = sum(m[i]*size[i]**2/sum(sorted((n[x] for x in menus[i][0]),
                   reverse=True)[:size[i]]) for i in active)
        rewards, counts = [], []
        responses = [s for s in safe_sets if s <= paid]
        for t in safe_sets:
            if paid & t:
                continue
            feasible = [a for a in responses if safe(t | a, F)]
            assert max(map(len, feasible)) >= gain
            counts.append(max(map(len, feasible)))
            a = max(feasible, key=lambda s: sum(u[x]/n[x] for x in s))
            reward = sum(u[x] for x in a)
            rhs = sum(m[i]*(denom[i]/size[i])**2 *
                      sum(n[x]/u[x] for x in menus[i][0]) for i in active)
            assert sum(m[i]*denom[i] for i in active)**2 <= reward*rhs
            rewards.append(reward)
        expected += probability*min(rewards)
        volume += probability*min(counts)
    assert expected >= target
    assert volume >= sum(l[i]*size[i]**2/sum(1+q[x] for x in menus[i][0]) for i in ids)


if __name__ == "__main__":
    full_law()
    for budget, weights in product([1, 5, 29], [[1]*8, [1, 3, 1, 7, 2, 8, 2, 1],
                                                [0, 0, 0, 0, 2, 0, 7, 3]]):
        trial(budget, weights)
    print("Adaptive quotas, rounding moments, regional weights and worst exterior passed.")
