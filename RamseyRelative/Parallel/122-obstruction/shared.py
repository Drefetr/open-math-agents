"""One shared point repairs Blocker. Run python -B shared.py."""
from itertools import combinations, product

from blocker import build
from test_guard import F, GROUPS, GUARD, independent, mask, members, safe
from check import edge, subsets
from guard import cap
from mixed import output
from witnesses import audit


def marks(g):
    return {(i, j) for i, row in enumerate(g) for j in members(row)
            if i < j and row & g[j]}


def augment(base, B, blocks):
    """Add five spokes. The only shared contact on a site edge is b."""
    U, V, W = blocks[1]
    c = next(members(U))
    b = next(members(B & base[c]))
    v, other = list(members(V))[:2]
    w = next(members(W))
    out = base.copy()
    for i, j in [(14, b), (14, c), (0, v), (1, other), (3, w)]:
        assert not out[i] & mask(j)
        edge(out, i, j)
    return out, b, c


def profile():
    # Site sets need only avoid bare site edges. Leave all further
    # triangle constraints out of this upper bound.
    bare = list(F)
    assert bare[4] & mask(14)
    bare[4] ^= mask(14)
    bare[14] ^= mask(4)
    lists = [s for s in subsets(32767) if independent(bare, s)]
    large = []
    for s in lists:
        k = s.bit_count()
        assert k <= 6
        lost_q = 4 if s & mask(12, 13) else 2 if s & mask(14) else 0
        assert k <= 3 + lost_q + bool(s & GROUPS[2])
        if k >= 4 and not s & (GROUPS[1] | GROUPS[2]):
            large.append(s)
    assert set(large) == {mask(0, 6, 7, 14), mask(0, 6, 12, 14),
                          mask(0, 3, 6, 12), mask(1, 3, 6, 12)}
    # Facts for the lower bounds on all augmentations.
    L, J = mask(0, 6, 7, 14), mask(1, 3, 6, 12)
    assert independent(F, L) and independent(F, J) and L & J == mask(6)
    assert all(F[s] & GROUPS[1] and F[s] & GROUPS[2] for s in members(L | J))
    assert L & ~(GROUPS[0] | GROUPS[3]) == mask(0)
    assert F[6] & GROUPS[1] == GROUPS[1] and independent(F, GROUPS[1])
    print("site sets", len(lists), "using both 4 and 14",
          sum(s & mask(4, 14) == mask(4, 14) for s in lists), "critical", len(large))


def verify(t):
    g, A, B, H, Q, blocks, fillers, S = build(t)
    V = (1 << len(g))-1
    D = V ^ 32767
    C = t+50
    su, sx = mask(19), blocks[0][0]
    q = list(members(Q))
    U2, V2, W2 = blocks[1]
    # Check which edges of a tight trace can have a core endpoint.
    assert independent(g, B | H)
    assert all(not g[i] & (B | H) for i in members(sum(blocks[0]) | W2))
    assert all(not g[i] & H for i in members(U2 | V2))
    for part in (U2, V2):
        for i in members(part):
            assert (g[i] & A).bit_count() == (g[i] & Q).bit_count() == 2
            assert (g[i] & B).bit_count() == 10
    # The two growing sets of twins, used also to lift the exact cap audit.
    ordinary_a = A & ~sum(mask(i) for i in list(members(A))[:3]) & ~g[q[0]]
    ordinary_b = B & g[19]
    assert [x.bit_count() for x in (ordinary_a, ordinary_b)] == [t-5, t-21]
    before = audit(g, V)
    assert cap(g) == C
    for first, second in product((A, A | su), (B, B | sx)):
        base = output(g, D, [first, second, H, Q], GUARD)
        out, b, c = augment(base, B, blocks)
        assert marks(out) == marks(base) | {
            (4, 14), (4, b), (14, b), (14, c), (14, q[0]), (14, q[1])}
        assert all(out[i] & out[j] & D == (mask(b) if (i, j) == (4, 14) else 0)
                   for i, j in combinations(range(15), 2) if F[i] & mask(j))
        after = audit(out, V)
        assert after == audit(g, D)+6 < before
        assert cap(out) == C
        witness = B | H | sum(blocks[0][:2]) | V2 | W2 | mask(12, 13, 14)
        assert witness.bit_count() == C and safe(out, V, witness)
        for graph in (g, out):
            for part in (ordinary_a, ordinary_b):
                assert len({graph[i] for i in members(part)}) == 1
            x, y = next(members(ordinary_a)), next(members(ordinary_b))
            assert graph[x] & mask(y) and not graph[x] & graph[y]

        # Forced two additions at 6 in any putative four-contact repair.
        # Check all 180 pairs directly, before any other additions that
        # do not touch sites 2,4,5. Their old witness then persists.
        opposite = S | fillers | Q | mask(15) | A | su | GROUPS[1]
        assert opposite.bit_count() == C
        cases = 0
        for h in members(U2 | V2):
            for b0 in members(g[h] & B):
                trial = base.copy()
                edge(trial, 6, h)
                edge(trial, 6, b0)
                assert safe(trial, V, opposite | mask(b0))
                cases += 1
        assert cases == 180
    print("t", t, "order", len(g), "4 enlargements, input and output cap", C,
          "marks", before, "to", after, "site-6 pairs per enlargement", cases)


if __name__ == "__main__":
    profile()
    verify(40)
    verify(41)
