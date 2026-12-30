"""Rebuild the examples, with an independent safe-size audit."""
from itertools import combinations, product

from test_guard import F, GROUPS, enumerate_repairs, mask, members, safe, GUARD
from check import edge, independent
from guard import build, run
from mixed import price, output
from witnesses import audit
from bare import OPPOSITE


def bound(g, C):
    # Direct safe-subset search with weight pruning. No hitting-set solver.
    twins = {}
    for i, row in enumerate(g):
        twins[row] = twins.get(row, 0) | mask(i)
    order = sorted(twins, key=lambda r: -twins[r].bit_count())
    classes = [twins[r] for r in order]
    reps = [next(members(s)) for s in classes]
    bare = [sum(mask(y) for y in members(r) if not g[y] & r) for r in order]

    def visit(i, taken, possible):
        if possible <= C:
            return
        assert i < len(classes), list(members(taken))
        N = order[i] & taken
        if not bare[i] & taken and all(not g[y] & N for y in members(N)):
            visit(i+1, taken | mask(reps[i]), possible)
        visit(i+1, taken, possible-classes[i].bit_count())

    # At a leaf possible equals the selected weight.
    visit(0, 0, len(g))


def lift(k):
    n, links = 2, [(0, 1)]
    for _ in range(2, k):
        links += [(i, j+n) for a, b in links for i, j in ((a, b), (b, a))]
        links += [(i+n, 2*n) for i in range(n)]
        n = 2*n+1
    return n, links


def extend(base, k):
    g = base.copy()
    n, links = lift(k)
    m = len(g)
    g.extend([0]*(3*n))
    for i, j in links:
        edge(g, m+i, m+j)
    blocks = []
    for i in range(n):
        for j in [*range(6, 15), 16]:
            edge(g, m+i, j)
        tri = [m+i, m+i+n, m+i+2*n]
        for a, b in combinations(tri, 2):
            edge(g, a, b)
        blocks.append(tuple(map(mask, tri)))
    return g, mask(*range(m, m+n)), blocks


def compare(t, linked):
    run(t, linked)
    base, A, B, H0, Q, blocks, su, sx = build(t, linked)
    C = t+30
    bound(base, C)
    p = mask(15)
    H = H0 | p
    for k in (0, 4, 5, 6):
        g, Z, triangles = extend(base, k) if k else (base, 0, [])
        V = (1 << len(g))-1
        D = V ^ 32767
        marks = audit(g, V)
        i = price(g, 0, 1, (mask(5), mask(2, 15)))
        j = price(g, 2, 3, (mask(1), mask(4)))
        l = price(g, 4, 5, (mask(3), mask(0)))
        assert i == mask(0, 1, 2, 5, 6, 15) | Q
        assert j == mask(1, 2, 3, 4, 6, 7, 8, 9, 10)
        assert l == mask(0, 3, 4, 5, 6, 11, 12, 13, 14)
        assert g[0] & g[1] & D == Q and g[3] & g[4] & D == H
        assert not g[1] & g[15] and not H & Q
        if linked:
            q = next(members(Q))
            for arm, mid in ((A, su), (B, sx)):
                path = [next(members(arm & g[q])), q, next(members(mid)), q+1]
                assert all(g[x] & mask(y) for x, y in zip(path, path[1:]))
                assert not mask(*path) & ~g[16] and D & mask(16)
        # D witnesses p and one B0 point block all root quartets.
        b0 = next(members(B & g[17]))
        pair = mask(15, b0)
        assert safe(g, D, pair)
        assert all(not safe(g, V, pair | mask(*q)) for q in combinations(range(6), 4))
        exceptional = [q for q in combinations(range(15), 4)
                       if not mask(*q) & (GROUPS[1] | GROUPS[2])
                       and independent(F, mask(*q))]
        assert len(exceptional) == 4
        assert all(F[s] & GROUPS[1] and F[s] & GROUPS[2]
                   for q in exceptional for s in q)
        assert all(g[i] & Z == Z for i in range(6, 15))
        for x, y in combinations(members(Z), 2):
            if g[x] & mask(y):
                assert safe(g, D, pair | mask(x, y))
        records = []
        for a in sorted({A, A | su}):
            for b in sorted({B, B | sx}):
                results = dict(enumerate_repairs(g, D, (a, b, H, Q), Z))
                hits = sum(v is not None for v in results.values())
                assert (hits == 0) == (k >= 5)
                assert (results[0, 2, 4, 6] is None) == (k >= 5)
                records.append(hits)
        target = C+2*len(triangles)
        old = output(g, D, [A, B, H, Q], GUARD)
        rev = [output(g, D, [a, b, H0, Q, p], OPPOSITE)
               for a, b in [(A | su, B | sx), (B | sx, A | su)]]
        repaired = old.copy()
        c, d, _ = blocks[0]
        for site, point in ((6, c), (0, d), (3, d)):
            edge(repaired, site, next(members(point)))
        after = audit(repaired, V)
        assert after == audit(g, D) < marks
        # New triangles cost one each. Check restriction preserves all old statuses.
        m = len(base)
        for graph in (g, old, *rev, repaired):
            for x, y in combinations(range(m), 2):
                if graph[x] & mask(y):
                    common = graph[x] & graph[y]
                    assert bool(common) == bool(common & ((1 << m)-1))
        extra = sum(map(sum, triangles))
        for tri in triangles:
            assert all(g[next(members(x))] & y for x, y in combinations(tri, 2))
        for omit in product(*blocks):
            chosen = sum(map(sum, blocks)) ^ sum(omit)
            for h, part in enumerate((p | H0 | B, p | Q | B, p | Q | A | su)):
                if h and chosen & sx:
                    continue
                E = part | chosen | (extra ^ Z)
                assert safe(g, D, E) and E.bit_count() == target-3
                assert safe(g, V, E | mask(2, 3, 5))
                graph = (old, *rev)[h]
                assert any(all(not graph[s] & E for s in q) and safe(graph, V, E | mask(*q))
                           for q in combinations(range(15), 4))
                if h == 0:
                    assert safe(repaired, V, E | mask(12, 13, 14))
        print("chi", k, "order", len(g), "cap", target, "safe", len(results),
              "feasible", records, "marks", marks, after)


if __name__ == "__main__":
    compare(20, False)
    compare(21, True)
