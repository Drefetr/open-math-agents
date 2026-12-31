"""Direct finite switch tests. The local error is measured over all switches."""
from itertools import product
from cut_rewiring import conflicts, edge, powers


def price(bad, shore, y):
    return min(len(d) for d in powers(shore)
               if not any(q <= (shore-d) | y for q in bad))


def run(m, graph, y, u, check_arc=False, check_support=False):
    ix = set(range(m))
    s = lambda a: set(a)
    t = lambda a: {i+m for i in a}
    bad = conflicts(s(ix) | t(ix) | y | u, graph)
    safe = lambda a: not any(q <= a for q in bad)
    assert all(safe(a) for a in (s(ix), t(ix), u, y))
    assert all(edge(i, i+m) in graph for i in ix)
    # A marked cross edge with no internal witness need not be in H.
    arcs = {(i, j) for i in ix for j in ix if i != j and
            any(edge(i, j+m) <= q <= s(ix) | t(ix) for q in bad)}
    mixed = {(i, j) for i in ix for j in ix if i != j and
             any(edge(i, j+m) | {x} in bad for x in y)}
    c = price(bad, u, y)
    a, b = [price(bad, shore, y) for shore in (s(ix), t(ix))]
    switches = {}
    D = 0
    for assign in product(range(3), repeat=m):
        A, B, Z = [{i for i in ix if assign[i] == bit} for bit in range(3)]
        if any(i in A and j in B for i, j in arcs):
            continue
        f = s(A) | t(B)
        assert safe(f)
        q = price(bad, f, y)
        switches[frozenset(A), frozenset(Z)] = q
        D = max(D, abs(q-c)-len(Z))
    def reachable(src, z, g):
        A = set(src-z)
        while True:
            more = {j for i, j in g if i in A} - z - A
            if not more:
                return frozenset(A)
            A |= more

    families = [{frozenset(i % m for i in q-y) for q in bad
                 if q & y and q <= y | side} for side in (s(ix), t(ix))]
    ps, pt = [[w for w in powers(ix) if len(w) == val and
               all(w & q for q in fam)] for val, fam in zip((a, b), families)]
    ks, kt = [set().union(*fam) for fam in families]
    for z in powers(ix):
        for first, second in product(ps, pt):
            A = reachable(second, z, arcs | mixed)
            if not A & first:
                assert switches[A, z] == 0 and len(z) >= c-D
        A = reachable(ks, z, arcs)
        if not A & kt:
            assert switches[A, z] >= a+b-2*len(z)
            assert 3*len(z) >= a+b-c-D
    if check_arc:
        A = reachable(pt[0], set(), arcs)
        assert not A & ps[0] and switches[A, frozenset()] == 1
        assert reachable(pt[0], set(), arcs | mixed) & ps[0]
    if check_support:
        A = reachable({0}, set(), arcs)
        assert a == 1 and frozenset({0}) in ps
        assert switches[A, frozenset()] == 0 and ks == {0, 1}
    return a, b, c, D


if __name__ == '__main__':
    mat = {edge(i, i+4) for i in range(4)}
    y, u = {8}, {9}
    base = mat | {edge(8, 9)}
    g = base | {edge(0, 5), edge(2, 7), edge(1, 6)}
    g |= {edge(8, i) for i in (4, 1, 6, 3)}
    run(4, g, y, u, check_arc=True)
    run(4, base | {edge(0, 1), edge(8, 0), edge(8, 1)}, y, u,
        check_support=True)
    cycle = {edge(i, 4+(i+1) % 4) for i in range(4)}
    g = base | cycle | {edge(8, 4), edge(8, 2)}
    assert run(4, g, y, u) == (1, 1, 1, 0)
    assert run(4, g-cycle, y, u) == (1, 1, 1, 1)
    print("Two-way switch cuts, missing arc, lost support and directed cycle passed")
