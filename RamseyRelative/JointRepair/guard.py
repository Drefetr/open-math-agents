"""Exact controls for Guard.md. Python 3.10+, standard library only."""
from functools import cache
from itertools import combinations, product

from bare import GUARD, OPPOSITE
from check import edge, independent, members, safe, subsets
from mixed import output, price
from paths import closure, path
from witnesses import audit, mask

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def build(t, linked):
    g = [0]*18

    def new(n):
        base = len(g)
        g.extend([0]*n)
        return ((1 << n)-1) << base

    def join(left, right):
        assert not left & right
        for i in members(left):
            for j in members(right):
                edge(g, i, j)

    hub, p, z, r = (mask(i) for i in [6, 15, 16, 17])
    Y = mask(7, 8, 9, 10)
    L = mask(11, 12, 13, 14)
    for i in range(6):
        edge(g, i, (i+1) % 6)
    join(hub, 63)
    join(Y, mask(2, 3, 4))
    join(L, mask(3, 4, 5))
    join(p, mask(1, 3, 4))
    A0, A1, A2, B0, B1, B2, H, Q = [new(n) for n in (t-10, 5, 5, t-10, 5, 5, 4, 4)]
    su = A0 & -A0 if linked else 0
    A0 ^= su
    q0 = Q & -Q if linked else 0
    q1 = q0 << 1
    A, B = A0 | A1 | A2, B0 | B1 | B2
    join(A, mask(1, 2))
    join(B, mask(0, 5))
    join(H, mask(3, 4))
    join(Q, mask(0, 1))
    join(Q ^ q0, mask(2, 5))
    join(A0, B)
    join(B0, A1 | A2)
    join((A ^ (A1 if linked else 0)) | Q, H)
    join(Y | L, A1 | A2 | B1 | B2)
    join(z, A1 | A2 | B1 | B2 | p | Q)
    join(r, B0 | p | Q)
    blocks = []
    for tops, a, b in ((hub, mask(2), mask(4)), (Y | z, A1, A2), (L | z, B1, B2)):
        c, d, e = (new(1 if tops == hub else 5) for _ in range(3))
        join(c, d | e)
        join(d, e)
        join(tops, c | d)
        join(c, a)
        join(d, b)
        blocks.append((c, d, e))
    sx = blocks[0][2] if linked else 0
    if linked:
        join(q0, A1 | B1)
        join(su, mask(1) | B0 | q0 | q1 | z)
        join(sx, mask(0) | q0 | q1 | z)
    return g, A, B, H, Q, blocks, su, sx


def cap(g):
    """Weighted minimum deletion to hit the hyperedges of bare pairs and triangles.

    Vertices with identical open neighbourhoods are independent twins.
    If one twin is selected, all can be selected without introducing
    a forbidden pair or triple. We can therefore branch on entire classes.
    """
    twins = {}
    for i, row in enumerate(g):
        twins[row] = twins.get(row, 0) | mask(i)
    groups, rows = list(twins.values()), list(twins)
    weight = [s.bit_count() for s in groups]
    n = len(groups)
    bad = set()
    for i, j in combinations(range(n), 2):
        if rows[i] & groups[j]:
            tips = rows[i] & rows[j]
            if not tips:
                bad.add(mask(i, j))
            for k in range(j+1, n):
                if tips & groups[k]:
                    bad.add(mask(i, j, k))

    @cache
    def solve(family):
        if not family:
            return 0, 0
        pairs = {b for b in family if b.bit_count() == 2}
        used = 0
        for b in family:
            used |= b
        i = max(members(used), key=lambda j: sum(1+2*(b in pairs)
                                                for b in family if b & mask(j)))
        x = mask(i)
        # Delete the chosen class, satisfying every constraint containing it.
        cost, lost = solve(frozenset(b for b in family if not b & x))
        drop = cost+weight[i], lost | x
        # Keep it. Former pair constraints now force the other endpoint out.
        forced = sum(b ^ x for b in pairs if b & x)
        cost, lost = solve(frozenset(b & ~x for b in family if not b & forced))
        keep = cost+sum(weight[j] for j in members(forced)), lost | forced
        return min(drop, keep)

    cost, lost = solve(frozenset(bad))
    V = (1 << len(g))-1
    omitted = sum(groups[j] for j in members(lost))
    assert omitted.bit_count() == cost and safe(g, V, V ^ omitted)
    return len(g)-cost


def profile():
    F, groups, _ = GUARD
    four = [I for I in subsets(32767 ^ (groups[1] | groups[2]))
            if I.bit_count() == 4 and independent(F, I)]
    assert len(four) == 4
    assert all(I & mask(6) and I & mask(0, 3) and I & mask(12, 14) for I in four)
    print("Forced selections", sorted(list(members(I)) for I in four))


def run(t, linked):
    g, A, B, H, Q, blocks, su, sx = build(t, linked)
    V = (1 << len(g))-1
    p = mask(15)
    assert not g[1] & g[15] and safe(g, V, 63)
    before = audit(g, V)
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert [s.bit_count() for s in [i, j, k, i | j | k, j | k]] == [10, 9, 9, 20, 15]
    D = V & ~(j | k)
    R = D & ~i
    W = R & ~(A | B | H)
    assert W == mask(16, 17) | sum(map(sum, blocks)) | su
    assert A | su == g[1] & R and A == g[1] & g[2] & R
    assert B | sx == g[0] & R and B == g[0] & g[5] & R
    assert (g[4] & g[3] & D) == H | p and not (H | p) & Q
    assert all(g[15] & g[h] == 0 for h in members(g[15] & D))
    assert all(g[b] & g[h] & D for b in members(B | sx) for h in members(H | p))
    assert (g[4] & g[3] & g[2]).bit_count() == 5
    assert (g[4] & g[3] & g[5]).bit_count() == 5
    for root, partner in ((1, 2), (0, 5)):
        domain = D & g[root]
        forced = (domain & g[partner]) | (p if root == 1 else 0)
        L = [g[i] & domain if mask(i) & domain else 0 for i in range(len(g))]
        M = [sum(mask(j) for j in members(row) if g[i] & g[j] & D)
             for i, row in enumerate(L)]
        assert path(L, M, forced) == (3 if linked else 100)
        assert (closure(L, M, forced) is None) == linked
    if linked:
        q0 = Q & -Q
        q1 = q0 << 1
        for centre, tip in [(su, A), (sx, B)]:
            start = tip & g[next(members(q0))]
            assert start.bit_count() == 5
            assert not (start | q0 | centre | q1) & ~g[16]
            assert all(g[next(members(centre))] & q for q in (q0, q1))
    C = cap(g)
    assert C == t+30
    for block in blocks:
        for a, b in combinations(block, 2):
            assert all(g[x] & b == b for x in members(a))
    # Every independent guard touches at most one part per block.
    # Test all choices of those three parts in all three orientations.
    traces = 0
    for omitted in product(*blocks):
        chosen = sum(map(sum, blocks)) ^ sum(omitted)
        for base in (p | B | H, p | Q | B, p | Q | A | su):
            if Q & base and chosen & sx:
                continue
            traces += 1
            E = base | chosen
            assert safe(g, D, E) and E.bit_count() == C-3
            assert safe(g, V, E | mask(2, 3, 5))
    assert traces == (45 if linked else 81)
    original = output(g, D, [A, B, H | p, Q, 0], GUARD)
    caps = [cap(original)] + [cap(output(g, D, [a, b, H, Q, p], OPPOSITE))
                              for a, b in [(A | su, B | sx), (B | sx, A | su)]]
    assert caps == [C+1]*3
    # Three spokes on two adjacent labels, with no edit to D.
    sites = list(members(V ^ D))
    c, d, _ = blocks[0]
    assert g[6] & D == c | d
    final = original.copy()
    for s, m in ((6, c), (0, d), (3, d)):
        edge(final, sites[s], next(members(m)))
    after = audit(final, V)
    assert after == audit(g, D) < before
    assert cap(final) == C
    print("Guard family", t, "linked", linked, "order", len(g), "input", C, "profiles", *caps,
          "repaired", C, "marks", before, "to", after, "traces", traces)


if __name__ == "__main__":
    profile()
    for t in (20, 24, 32):
        run(t, False)
    for t in (21, 24, 32):
        run(t, True)
