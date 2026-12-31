"""Exact controls for OmissionForest.md. No numerical Ramsey data."""
from fractions import Fraction
from itertools import product
from cut_rewiring import edge, powers, rank


def packing():
    # Two groups of four, admitted by different one-point requests.
    groups = [set(range(4)), set(range(4, 8))]
    base = {8, 9}
    graph = {edge(x, i+8) for i, group in enumerate(groups) for x in group}
    graph |= {edge(i, i+4) for i in range(4)}
    cap = rank(set(range(10)), graph)
    a, s = cap-len(base), 1
    r, p = len(groups), Fraction(1, 2*cap)
    mean = Fraction()
    for selected in powers(range(r)):
        kept = set().union(*(groups[i] for i in selected))
        prob = p**len(selected)*(1-p)**(r-len(selected))
        lower = len(kept)-sum(e <= kept for e in graph)
        mean += prob*lower
        assert lower <= a+s*len(selected)
    assert Fraction(3*s*r, 2*cap) <= mean <= a+s*r*p
    assert 4*s*r <= 4*cap*a


def witnesses(lists, offset):
    universe = set().union(*(b for row in lists for b in row))
    choices = powers(universe)
    sites = set(range(len(lists)))

    def hits(j):
        return [p for p in choices if all(b & p for v in j for b in lists[v])]

    cost = {j: min(map(len, hits(j))) for j in powers(sites)}
    shapes = set()
    for j, t in cost.items():
        if len(j)-t <= offset or any(len(i)-cost[i] > offset for i in cost if i < j):
            continue
        assert t == len(j)-1-offset
        assert all(cost[j-{v}] == t for v in j)
        for p in hits(j):
            if len(p) != t:
                continue
            used = {v: set().union(*lists[v]) & p for v in j}
            assert all(sum(x in used[v] for v in j) >= 2 for x in p)
            remaining = set(j)
            sizes = []
            while remaining:
                comp = {remaining.pop()}
                while True:
                    more = {v for v in remaining if any(used[v] & used[w] for w in comp)}
                    if not more:
                        break
                    comp.update(more)
                    remaining -= more
                pts = set().union(*(used[v] for v in comp))
                sizes.append(len(comp))
                assert len(pts) < len(comp)
                for last in comp:
                    earlier = set().union(*(used[v] for v in comp-{last}))
                    assert used[last] <= earlier
                    assert all(b & earlier for b in lists[last])
            shapes.add(tuple(sorted(sizes)))
    return shapes


def minimality():
    # The first family also shows why an arbitrary nonminimal failure
    # need not have shared omissions at every point.
    assert witnesses([[{0}], [{0}], [{1}]], 0) == {(2,)}
    assert (1, 2, 3) in witnesses([[], [{0}], [{0}], [{1}], [{1}, {2}], [{2}]], 2)
    assert witnesses([[{0, 1}], [{1, 2}], [{0, 2}]], 0) == {(2,)}
    assert (3,) in witnesses([[{0, 2}], [{1, 3}], [{0, 4}, {1, 5}]], 0)
    assert (5,) in witnesses([[{0}, {1}, {2}, {3}]]*5, 0)


def conditional():
    # Unequal legal domain sizes. These fibres are uniform under a uniform
    # global assignment, even though sequential greedy choices may bias them.
    rows = [{0}, {1}, {1, 2}, {2}, {3}]
    sites = set(range(5))
    edges = {edge(v, (v+1) % 5) for v in sites}
    def legal(a):
        return all(not rows[a[v]] & rows[a[w]] for v, w in edges)
    allowed = [a for a in product(range(len(rows)), repeat=5) if legal(a)]
    assert allowed
    for j in powers(sites):
        if any(e <= j for e in edges):
            continue
        outside = sorted(sites-j)
        fibres = {}
        for a in allowed:
            key = tuple(a[v] for v in outside)
            fibres.setdefault(key, set()).add(tuple(a[v] for v in sorted(j)))
        for key, fibre in fibres.items():
            fixed = dict(zip(outside, key))
            domains = [[i for i, row in enumerate(rows)
                        if all(not row & rows[fixed[v]] for v in outside if edge(u, v) in edges)]
                       for u in sorted(j)]
            assert fibre == set(product(*domains))


if __name__ == "__main__":
    packing()
    minimality()
    conditional()
    print("Group sampling, shared omissions, component bounds and conditional domains passed.")
