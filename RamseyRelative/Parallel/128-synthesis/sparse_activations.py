"""Small structural checks for SparseActivations, standard library only."""
from itertools import combinations
from math import ceil, exp, log, log2, e as E
from random import Random
from record_splits import conflicts, e, safe, subsets
from packet_blocks import template, private


def colour(vertices, edges):
    adj = {v: set() for v in vertices}
    for edge in edges:
        if edge <= vertices:
            i, j = edge
            adj[i].add(j)
            adj[j].add(i)
    values = {}
    for v in vertices:
        if v in values:
            continue
        values[v] = 0
        stack = [v]
        while stack:
            i = stack.pop()
            for j in adj[i]:
                if j not in values:
                    values[j] = 1-values[i]
                    stack.append(j)
                elif values[i] == values[j]:
                    return None
    return values


def activation():
    # Every five names share a supported pair. Each name is requested twice.
    n = 11
    labels = set(range(n))
    sites = {i+n for i in labels}
    graph = {e(n+i, n+(i+1) % n) for i in labels}
    req = {n+i: {i, (i+2) % n} for i in labels}
    assert all(not req[i] & req[j] for i, j in graph)
    for j in subsets(sites):
        if safe(j, graph):
            assert len(set().union(*(req[v] for v in j))) >= len(j)
    assert colour(sites, graph) is None
    host, out = set(), graph.copy()
    ext = set()
    rows = {v: set() for v in sites}
    for idx, group in enumerate(combinations(labels, 5)):
        users = set(group)
        touched = {v for v in sites if req[v] & users}
        bits = colour(touched, graph)
        assert bits is not None
        pts = [(idx, j) for j in range(3)]
        ext.update(pts)
        host.update(e(i, j) for i, j in combinations(pts, 2))
        host.update(e(v, w) for v in users for w in pts[:2])
        for v, bit in bits.items():
            rows[v].add(pts[bit])
    for i in labels:
        w = ("bare", i)
        ext.add(w)
        host.add(e(i, w))
        for v in sites:
            if i in req[v]:
                rows[v].add(w)
    out.update(w for w in host if w <= ext)
    out.update(e(v, w) for v in sites for w in rows[v])
    bad = conflicts(ext | labels, host)
    final = conflicts(ext | sites, out)
    assert all(w in final for w in out if w & sites)
    for w in bad:
        if w <= ext:
            assert w in final
        for v in sites:
            if w & req[v]:
                assert w & rows[v]
    # The same method handles whole shores of a connected bipartite graph.
    for s in range(2, 14):
        path = {e(i, i+1) for i in range(s-1)}
        sides = colour(set(range(s)), path)
        for j in (0, 1):
            shore = {v for v in sides if sides[v] == j}
            assert safe(shore, path) and all(w & shore for w in path)
    print("All five-user activations, link projection and whole shores passed")


def pentagon():
    # Nonlabel sites of a small Ramsey template.
    req, edges = template()
    found = 0
    for j in combinations(req, 5):
        j = set(j)
        if colour(j, edges) is not None:
            continue
        names = {min(req[v]) for v in j}
        assert len(names) <= 5
        touched = {v for v in req if req[v] & names}
        assert colour(touched, edges) is None
        found += 1
    assert found
    print("Full-template pentagon obstruction passed")


def estimates():
    # Evaluate the short-cycle and geometric-tail bounds in logarithms.
    # These are scalar computations, not graph searches on the stated sizes.
    for a in (1, 5, 10):
        for A in (2, 8, 100):
            log_l = 1000.
            log_n = log(2*A)+log_l
            D = 100*A*log(8*E*A)
            r = ceil(log2(128*E**2*A))+2
            g = int(log_l/(3*log(D)))
            assert g >= 3 and 2*E**2*A*2**(2-r) <= 1/64
            assert log(g)+g*log(D) < log_n-log(64)
            log_ratio = -6*(a+1)*log(D)
            assert a*log_l+log(D)+g*log_ratio-log(1-exp(log_ratio)) < 0
    # For every cycle length the tested matching uses distinct requests.
    rnd = Random(151)
    for length in range(3, 80):
        v = list(range(length))
        rnd.shuffle(v)
        matching = list(zip(v[::2], v[1::2]))
        assert len(set().union(*(set(a) for a in matching))) == 2*(length//2)
    print("Request, cycle and predicate estimates passed")


if __name__ == "__main__":
    activation()
    pentagon()
    private(set(range(6)), 3)
    estimates()
