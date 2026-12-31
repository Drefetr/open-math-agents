"""Exact finite controls for ContactExpansion.md. Run with assertions."""
from fractions import Fraction
from math import comb
from cut_rewiring import edge, powers, safe, rank, conflicts


def costs(lists, graph, delta, m, b, h, r, slope=1):
    q = len(lists)
    loads, tail = [], Fraction()
    for a in lists:
        n = len(a)
        assert b+h-1 < n
        load = Fraction()
        for z in lists:
            e = sum(edge(i, j) in graph for i in a for j in z if i != j)
            load += Fraction(e+(delta+1)*len(a & z), n*len(z))
        loads.append(r*load)
        for j in range(1, b+1):
            t = slope*(j-1)+h
            tail += comb(m, j)*comb(n, t)*Fraction(2*t, n)**(r*j)
    assert len(loads) == q
    return max(loads), tail


def finite_bounds():
    # Nonzero overlap, ordinary edges and both template neighbours.
    lists = [set(range(512)), set(range(256, 768))]
    graph = {edge(i, i+1) for i in range(0, 768, 2)}
    load, tail = costs(lists, graph, 2, 5, 2, 1, 8)
    assert load == Fraction(3, 32) and 0 < tail < 1
    assert costs(lists, graph, 2, 5, 2, 1, 8, slope=3)[1] < 1
    dense = {edge(i, j) for i in range(10) for j in range(10, 20)}
    assert costs([set(range(10)), set(range(10, 20))],
                 dense, 2, 5, 2, 0, 1)[0] > 1
    return load, tail


def output_test(h):
    core = set(range(5))
    old = core | {5, 6}
    e = {edge(5, 6)}
    cap = rank(old, e)
    sites = set(range(7, 12))
    cycle = {edge(i+7, (i+1) % 5+7) for i in core}
    original = old | (sites-{11})
    g = e | {edge(i, j) for i in core for j in original-old}
    assert rank(original, g) == cap == 6
    assert rank(sites, cycle) == 2
    rows = {i+7: ({i, (i+2) % 5} if h else {i}) for i in core}
    for i, j in cycle:
        assert rows[i].isdisjoint(rows[j])
    for js in safe(sites, cycle):
        if js:
            assert len(core & set.union(*(rows[i] for i in js))) >= len(js)+h
    output = e | cycle | {edge(i, v) for i in sites for v in rows[i]}
    assert conflicts(old | sites, output) == output
    assert len(old | sites) == len(original)+1
    assert rank(old | sites, output) == cap
    missed = 0
    for t in safe(old, e):
        d = cap-len(t)
        if d < 2:
            assert len(core-t) <= d+h
            available = {i for i in sites if rows[i].isdisjoint(t)}
            missed += bool(available)
            assert max(len(s) for s in powers(available)
                       if not any(a <= s for a in cycle)) <= d
    return missed


def variable_overlap():
    # Directly compare the sum of pair-event probabilities at one variable
    # with the cost for ordered edges and intersections.
    a, z = set(range(6)), set(range(3, 9))
    g = {edge(1, 4), edge(2, 7), edge(4, 5)}
    for u, v in [(a, a), (a, z), (z, a)]:
        n = len(u)*len(v)
        prob = Fraction(sum(i == j or edge(i, j) in g for i in u for j in v), n)
        prob += 2*Fraction(len(u & v), n)
        count = sum(len(pair & u)*len(pair & v)-len(pair & u & v) for pair in g)
        assert prob == Fraction(count+3*len(u & v), n)


if __name__ == "__main__":
    variable_overlap()
    cost, bound = finite_bounds()
    assert output_test(0) > 0 and output_test(1) == 0
    print("Order gain, missed rows and overlap passed.", cost, float(bound))
