"""Run with python -B check116.py from this directory."""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import build, cap, run
from check import independent, members, safe
from paths import closure, path
from witnesses import audit, mask


def record(g, D, domain):
    L = [row & domain if domain & mask(i) else 0 for i, row in enumerate(g)]
    W = {(i, j): g[i] & g[j] & D for i in members(domain)
         for j in members(L[i])}
    M = [sum(mask(j) for j in members(row) if W[i, j])
         for i, row in enumerate(L)]
    return L, W, M


def verify(t, root, partner):
    g, A, B, H0, Q, blocks, su, sx = build(t, True)
    D = (1 << len(g)) - (1 << 15)
    H = H0 | mask(15)
    z = 16
    s = next(members(su if root else sx))
    domain = D & g[root]
    F = domain & g[partner] | (mask(15) if root else 0)
    q = next(members(Q))
    L, W, M = record(g, D, domain)
    starts = (A if root else B) & g[q]
    expected = [(i, q) for i in members(starts)] + [(s, q), (s, q+1)]
    assert len(expected) == 7
    assert W == {(i, j): mask(z) for a, b in expected
                 for i, j in [(a, b), (b, a)]}
    assert closure(L, M, F) is None and path(L, M, F) == 3
    assert g[s] & g[z] & D == mask(q, q+1)
    h = [row & D if i >= 15 else 0 for i, row in enumerate(g)]
    h[s] ^= mask(z)
    h[z] ^= mask(s)
    L2, W2, M2 = record(h, D, domain)
    assert L2 == L and all(w == (0 if s in pair else mask(z))
                           for pair, w in W2.items())
    U = closure(L2, M2, F)
    assert path(L2, M2, F) == 100 and U & domain == F
    for i, row in enumerate([H, F]):
        assert independent(h, row)
        h[i] = row
        for j in members(row):
            h[j] |= mask(i)
    V = D | mask(0, 1)
    audit(h, V)
    # For each site pattern check all minimal ambient conflicts with
    # the returned labels. At most three exterior labels are involved.
    for I in (0, 1, 2, 3):
        back = mask(2, 5, 3) | (mask(4) if I & 1 else 0)
        if I & 2:
            back |= mask(root)
        assert back.bit_count() == 3 + I.bit_count()
        for i, j in combinations(members(D | back), 2):
            if not g[i] & mask(j):
                continue
            tips = g[i] & g[j]
            conflicts = [mask(i, j, k) for k in members(tips) if k > j]
            if not tips:
                conflicts.append(mask(i, j))
            for bad in conflicts:
                if not bad & ~(D | back):
                    assert not safe(h, V, I | (bad & D))
    # Remove the 13 unused isolated placeholders.
    value = cap(h) - 13
    assert value == t + 27
    print(t, "ux"[1-root], "edges", len(expected), "order", V.bit_count(),
          "cap", value)


if __name__ == "__main__":
    run(21, True)
    for t in (21, 24, 32):
        for pair in [(1, 2), (0, 5)]:
            verify(t, *pair)
