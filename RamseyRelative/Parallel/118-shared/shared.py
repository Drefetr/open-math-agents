"""Run with python -B. Local separation examples, no Ramsey computations."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import audit, build, edge, independent, mask, members, price, run, safe


def erase(g, i, j):
    assert g[i] & mask(j) and g[j] & mask(i)
    g[i] ^= mask(j)
    g[j] ^= mask(i)


def prune(g, D, protected):
    h = g.copy()
    while True:
        moves = []
        for v in sorted({v for pair in protected for v in pair}):
            targets = mask(*(z for pair in protected if v in pair for z in pair if z != v))
            unseen = h[v] & D
            while unseen:
                shores = [unseen & -unseen, 0]
                todo = shores[0]
                while todo:
                    z = next(members(todo))
                    todo ^= mask(z)
                    side = int(bool(shores[1] & mask(z)))
                    new = h[z] & unseen & ~(shores[0] | shores[1])
                    shores[1-side] |= new
                    todo |= new
                unseen &= ~(shores[0] | shores[1])
                if all(independent(h, side) for side in shores):
                    for side in (0, 1):
                        if targets & shores[side] and shores[1-side] and not targets & shores[1-side]:
                            moves.append((v, shores[1-side]))
        if not moves:
            return h
        v, lost = moves[0]
        for z in members(lost):
            erase(h, v, z)
        assert all(h[t] & mask(z) for t, z in protected)


def example(size):
    g, A, B, H0, T, blocks, su, sx = build(21, True)
    V = (1 << len(g)) - 1
    q0, q1, *extra = members(T)
    J = mask(q0, *extra[:size-1])
    for t in members(J):
        for z in members(g[t] & (H0 | mask(2, 5))):
            erase(g, t, z)
        for r in (3, 4):
            edge(g, t, r)
    audit(g, V)
    assert safe(g, V, 63) and not g[1] & g[15]
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert [m.bit_count() for m in (i, j, k, i | j | k, j | k)] == [10, 9, 9, 20, 15]
    D = V & ~(j | k)
    R = D & ~i
    H = g[3] & g[4] & D
    assert H == H0 | J | mask(15) and T == g[0] & g[1] & D
    assert independent(g, H)
    b = next(members(B & g[q0]))
    assert safe(g, D, mask(q0, b)) and not safe(g, V, mask(q0, b, 0))
    assert not mask(q0, b) & (A | su | (T ^ J) | (g[6] & D))
    # The sole nontrivial component at q0 is a star centred at 16.
    link = g[q0] & D
    leaves = link & g[16]
    assert leaves and independent(g, link ^ mask(16))
    edited = g.copy()
    erase(edited, q0, 16)
    audit(edited, D)
    for r, c, arm, s in ((1, 2, A, su), (0, 5, B, sx)):
        old = R & g[r]
        assert old == arm | s and independent(g, old)
        assert T & g[c] == T ^ J and old & g[c] == arm
        assert arm & g[q0] and s & g[q1] & g[q0] & g[16]
        # S = all unshared tips. The residual edges are now bare.
        excluded = sum(mask(z) for z in members(old) if g[z] & (T ^ J))
        assert excluded == s
        row = (T ^ J) | arm | (mask(15) if r == 1 else 0)
        assert independent(g, row)
        protected = [(t, z) for t in members(J) for z in members(g[t] & excluded)]
        assert protected and all(g[t] & g[z] & D for t, z in protected)
        for h in (edited, prune(g, D, protected)):
            assert all(h[t] & mask(z) and not h[t] & h[z] & D for t, z in protected)
    print("J", size, "prices 10 9 9, both paths, hub conflict, both cuts repaired")


if __name__ == "__main__":
    run(21, True)
    for size in (3, 2, 1):
        example(size)
