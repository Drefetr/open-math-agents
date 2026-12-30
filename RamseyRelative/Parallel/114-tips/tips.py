"""Run with python -B tips.py from this directory. Standard library only."""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import (GUARD, audit, cap, edge, independent, mask, members, output,
                   price, profile, run, safe)

if not __debug__:
    raise RuntimeError("Enable assertions")


def example():
    x, u, y, v, w, l, a = range(7)
    s, t, p = 7, 11, 15
    A, b, h, z, r, c, d = range(20, 27)
    b2 = 27
    g = [0]*28
    V = (1 << len(g))-1

    def star(i, row):
        for j in row:
            edge(g, i, j)

    for i in range(6):
        edge(g, i, (i+1) % 6)
    star(a, range(6))
    for i in range(7, 11):
        star(i, [y, v])
    for i in range(11, 15):
        star(i, [w, l])
    star(s, [w, b])
    star(t, [v, b, b2, z, r])
    star(p, [u, v, w])
    for i in range(16, 20):
        star(i, [x, u])
    star(A, [u, y, b, b2])
    star(b, [x, l, r])
    star(b2, [x, l, z])
    star(h, [v, w])
    for i in (z, r, c, d):
        star(i, [A, 16])
    star(z, [r])
    star(c, [d, a, x])
    star(d, [a, w])

    before = audit(g, V)
    i = price(g, x, u, (mask(l), mask(y, p)))
    j = price(g, y, v, (mask(u), mask(w)))
    k = price(g, w, l, (mask(v), mask(x)))
    D = V & ~(j | k)
    Q = mask(*range(16, 20))
    H = mask(p, h)
    assert [m.bit_count() for m in (i, j, k, j | k, i | j | k)] == [10,9,9,15,20]
    assert g[u] & g[p] == 0 and g[v] & g[w] & D == H
    assert i & D == Q | mask(p) and g[x] & g[u] & D == Q
    assert g[y] & g[v] & g[w] == mask(a, s)
    assert g[l] & g[w] & g[v] == mask(a, t)
    assert D & g[u] & g[y] == mask(A) and D & g[x] & g[l] == mask(b,b2)
    assert safe(g, V, 63)

    # All legal K locations for each critical point, starting with fixed rows.
    F, groups, _ = GUARD
    classes = [mask(A), mask(b,b2), H, Q, 0]
    sites = list(members(V ^ D))
    base = output(g, D, classes, GUARD)

    def insert(graph, point, slots):
        for slot in slots:
            edge(graph, sites[slot], point)

    def legal(graph):
        rows = [graph[m] & D for m in sites]
        return all(independent(g, row) and all(not row & rows[j]
                   for j in members(F[i])) for i, row in enumerate(rows))

    for point in (b, b2, z, r, c, d):
        allowed = []
        for slots in [(6,), (0, 3), (12, 14)]:
            trial = base.copy()
            insert(trial, point, slots)
            if legal(trial):
                allowed.append(slots)
        assert allowed == ([] if point in (b,b2) else [(0, 3)])
    assert g[z] & mask(r) and g[c] & mask(d)
    for roots, failures in [
        (mask(a,x,y,w), [mask(c), mask(d)]),
        (mask(x,y,v,t), [mask(b2,z), mask(b,r)]),
        (mask(y,w,l,s), [mask(b)])]:
        assert safe(g, V, roots)
        for E in failures:
            assert safe(g, D, E) and not safe(g, V, E | roots)

    final = base.copy()
    insert(final, z, (0, 3))
    assert legal(final)
    after = audit(final, V)
    assert after == audit(g, D) < before
    # Check the joint lift even without assuming a maximum trace.
    domain = D & ~(mask(A,z) | Q)
    roots = mask(x,y,w,t,s)
    count = 0
    for size in range(domain.bit_count()+1):
        for chosen in combinations(members(domain), size):
            E = mask(*chosen)
            if safe(g, D, E):
                assert safe(g, V, (E & ~mask(b)) | roots)
                count += 1
    print("Local joint lifts", count, "caps", cap(g), cap(base), cap(final),
          "marks", before, "to", after)


if __name__ == "__main__":
    profile()
    run(21, True)
    example()
