"""Structural guard obstruction. Run python -B survive.py."""
from itertools import product
from tips import (GUARD, audit, cap, edge, independent, mask, members, output,
                  price, safe)
from guard import build


def variant(n, ny, nl):
    g, A, B, H, Q, blocks, su, sx = build(n, True)
    c, d, e = [next(members(part)) for part in blocks[0]]
    assert sx == mask(e)
    def remove(i, j):
        assert g[i] & mask(j)
        g[i] ^= mask(j)
        g[j] ^= mask(i)
    for i in range(7+ny, 11):
        remove(i, 4)
    for i in range(11+nl, 15):
        remove(i, 3)
    remove(c, 2)
    q0, q1, q2, q3 = members(Q)
    for i in [0, q0, q1, 16]:
        remove(e, i)
        edge(g, c, i)
    A1 = g[q0] & A
    A2 = g[7] & A & ~A1
    def join(left, right):
        for i in members(left):
            for j in members(right & ~g[i]):
                edge(g, i, j)
    join(mask(c,e), A2)
    join(mask(d), A1)
    join(mask(d), mask(q2))
    join(mask(e), mask(q3))
    for C, D, E in blocks[1:]:
        for part, arm, q in [(C,A1,q1), (D,A2,q2), (E,A2,q3)]:
            join(part, arm | mask(q))
    b0 = next(members(B))
    for _ in range(4):
        twin = len(g)
        g.append(0)
        join(mask(twin), g[b0])
        B |= mask(twin)
    return g, A, B, H, Q, blocks, su, mask(c)


def verify(n, ny, nl):
    g, A, B, H0, Q, blocks, su, sx = variant(n, ny, nl)
    V = (1 << len(g))-1
    marks = audit(g, V)
    p = mask(15)
    H = H0 | p
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert [m.bit_count() for m in (i, j, k, i | j | k, j | k)] == [10,9,9,20,15]
    D = V & ~(j | k)
    R = D & ~i
    assert g[3] & g[4] & D == H and not H & Q
    assert g[0] & g[1] & D == Q and i & D == Q | p
    assert safe(g, V, 63) and not g[1] & g[15]
    assert A == R & g[1] & g[2] and B == R & g[0] & g[5]
    assert A | su == R & g[1] and B | sx == R & g[0]
    assert all(g[h] & g[b] & D for h in members(H) for b in members(B | sx))
    assert independent(g, g[15] & D)
    Y = g[2] & g[3] & g[4] & ~mask(6)
    L = g[5] & g[3] & g[4] & ~mask(6)
    assert Y == mask(*range(7, 7+ny)) and L == mask(*range(11, 11+nl))

    q0, q1, _, _ = members(Q)
    for arm, middle, root, partner in [(A, su, 1, 2), (B, sx, 0, 5)]:
        start = arm & g[q0]
        assert start.bit_count() == 5
        path = start | mask(q0, q1) | middle
        assert not path & ~(D & g[root] & g[16])
        assert g[partner] & path == start | mask(q1)
        assert middle & g[q0] & g[q1]
        assert not (start | middle) & ~R
    # Monotone marks as more tips are switched on.
    if (ny, nl) != (1, 1):
        low = variant(n, 1, 1)[0]
        for v in range(len(g)):
            assert not low[v] & ~g[v]
            for w in members(low[v]):
                assert bool(low[v] & low[w]) == bool(g[v] & g[w])

    F, (ma, mb, mh, mq, _), _ = GUARD
    four = mask(0, 6, 12, 14)
    assert independent(F, four) and four & ~(ma | mq) == mask(0)
    assert all(F[v] & mb and F[v] & mh for v in members(four))
    for block in blocks:
        for part in block:
            assert independent(g, part)
            for u in members(part):
                assert g[u] & A and g[u] & Q
                assert not (sum(block) ^ part) & ~g[u]

    C = n+34
    base = output(g, D, [A, B, H, Q, 0], GUARD)
    sites = list(members(V ^ D))
    installed = mask(*(sites[v] for v in members(four)))
    count = 0
    for omitted in product(*blocks):
        E = H | B | (sum(map(sum, blocks)) ^ sum(omitted))
        assert E.bit_count() == C-3 and safe(g, D, E)
        assert safe(g, V, E | mask(2, 3, 5))
        assert safe(base, V, E | installed)
        # Disjoint records for the hub, every Y and every L, at once.
        c, d, _ = blocks[0]
        assert E & (c | d) & g[6] & (g[0] | g[4])
        Bprime = B & g[7]
        assert Bprime.bit_count() == 10
        for s in members(Y):
            assert all(g[s] & mask(b) and not g[s] & g[b]
                       for b in members(Bprime))
        row = next(part for part in blocks[2][:2] if part & E)
        neighbours = B & g[next(members(row))]
        assert neighbours.bit_count() == row.bit_count() == 5
        for u in members(row):
            assert not neighbours & ~g[u]
            assert all(g[u] & g[b] & D for b in members(neighbours))
        for t in members(L):
            assert not (row | neighbours) & ~g[t]
        count += 1
    assert count == 27
    if (ny, nl) == (1, 1):
        assert cap(g) == C and cap(base) == C+1
        print("parameter", n, "order", len(g), "cap", C, "base", C+1,
              "marks", marks, "to", audit(base, V), "traces", count)
    # One link erasure in D, then a hub cover in the new graph.
    c, d, e = (next(members(part)) for part in blocks[0])
    assert g[6] & D == mask(c, d)
    drop = (A & g[c]) | mask(q0, q1, d)
    keep = mask(e, 16)
    assert g[c] & D == drop | keep
    assert independent(g, drop) and independent(g, keep)
    assert all(g[v] & keep for v in members(drop))
    edited = base.copy()
    for v in members(drop):
        edited[c] ^= mask(v)
        edited[v] ^= mask(c)
    assert all(not edited[c] & edited[v] & D for v in members(keep))
    assert not edited[c] & A
    for site, vertex in [(6, c), (0, d), (3, d)]:
        edge(edited, sites[site], vertex)
    after = audit(edited, V)
    assert after == audit(edited, D) < audit(base, V)
    assert all(not edited[v] & edited[u] for v in sites for u in members(edited[v]))
    if (ny, nl) == (1, 1):
        result = cap(edited)
        assert result <= C
        print("after erasure and hub guard", result, "marks", after)
    return count


if __name__ == "__main__":
    for n in (21, 25):
        total = sum(verify(n, y, l) for y, l in product(range(1, 5), repeat=2))
        print("multiplicity pairs", 16, "traces", total)
