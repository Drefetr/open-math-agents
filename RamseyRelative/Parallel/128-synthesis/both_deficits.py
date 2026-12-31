"""Finite checks for BothDeficits.md. No asymptotic threshold claimed."""
from itertools import combinations
from math import ceil, log
from cut_rewiring import conflicts, edge, powers


def banks(a):
    r = 4*a
    indices = range(r+1)
    s = [{('s', i, j) for j in range(a if i == 0 else 2)} for i in indices]
    t = [{('t', i, j) for j in range(a if i == 0 else 2)} for i in indices]
    left, right = set.union(*s), set.union(*t)
    x = ('x', 0)
    z = {('z', i) for i in range(1, r+1)}
    extra = z | {x}
    graph = {edge(i, j) for i in left for j in right if i[1] != j[1]}
    for v in extra:
        graph.update(edge(v, w) for w in s[v[1]] | t[v[1]])
    graph.update(edge(x, w) for w in z)
    assert conflicts(left | right | extra, graph) == graph

    def nb(u):
        return set().union(*(e-u for e in graph if e & u))

    def safe(u):
        return all(not e <= u for e in graph)

    n = len(left)
    assert safe(left) and safe(right)
    # Each extra point excludes its own distinct bank part.
    assert len({u[1] for u in extra}) == len(extra)
    assert all(nb({u}) >= s[u[1]] | t[u[1]] for u in extra)
    # A selection spanning both banks must use just one index.
    assert all(edge(i, j) in graph for i in left for j in right if i[1] != j[1])
    assert max(len(s[j] | t[j]) for j in indices)+len(extra) <= n
    v = (left-nb({x})) | {x}
    e = (right-nb(z)) | z
    assert safe(v) and safe(e) and not v & e
    assert len(nb({x}) & right) == a
    assert len(nb({x}) & e) == a+r
    assert all(edge(x, w) in graph and edge(w, min(s[w[1]])) in graph
               and min(s[w[1]]) in v for w in z)
    f, m = 8*r, 1
    dv, de = (n-len(v))*f, (n-len(e))*m
    price = (f-m)*a+m*len(nb({x}) & e)
    assert de <= f/4 and min(price-dv-f, price-de-f) > 0
    assert price == dv+de+f


def displacement():
    # An old triangle blocker is destroyed by a new point seeing one end.
    x, a, b, z, w, u, v = range(7)
    graph = {edge(i, j) for i, j in [(x, a), (x, b), (a, b), (x, z),
                                      (x, w), (z, w), (a, z), (x, u), (u, v)]}
    bad = conflicts(set(range(7)), graph)
    assert not any(all(edge(i, j) in graph for i, j in combinations(k, 2))
                   for k in combinations(range(7), 4))
    base, plant = {a, b, u}, {z, w}
    new = (base-{a}) | plant
    for f in [base, new]:
        assert not any(t <= f for t in bad)
        assert {x, u} in bad and u in f
        assert min(len(d) for d in powers(f)
                   if not any(t <= (f-d) | {x} for t in bad)) == 2
    assert {x, z, w} in bad and {x, a, b} in bad


def parameters():
    for ell in [10000, 50000, 100000]:
        r = ceil(100*ell)
        k = int(0.1*(ell/log(ell))**0.5)
        s = 64*k*r**k
        l = s+1+ceil(4*k*ell)
        assert 1+k*log(2*k*l) < ell/4
        assert k*log(r) < ell/4
    for a in [8, 64, 1024]:
        f = 10000*a**3
        d = a
        m = f//(96*a*a)
        assert d+12*a*a*m <= f/4
        assert a*m-d > 0 and f+a*m-2*d-12*a*a*m >= f/2


if __name__ == '__main__':
    banks(2)
    banks(3)
    displacement()
    parameters()
    print("Two deficits, equality control, displaced triangle and parameter checks passed")
