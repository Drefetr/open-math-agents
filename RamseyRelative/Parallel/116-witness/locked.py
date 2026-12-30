"""Check the finite interface of the paper construction in README section 6."""
from itertools import product
from check116 import build, record, mask, members


def check(t):
    g, A, B, H0, Q, _, su, sx = build(t, True)
    D = (1 << len(g)) - (1 << 15)
    z = 16
    q = next(members(Q))
    locks = set()
    paths = trials = 0
    for r, c, arm, centre in [(1, 2, A, su), (0, 5, B, sx)]:
        P = D & g[r]
        assert not P & mask(z)
        L, W, _ = record(g, D, P)
        s = next(members(centre))
        starts = list(members(arm & g[q]))
        expected = [(a, q) for a in starts] + [(q, s), (s, q+1)]
        assert len(starts) == 5
        assert W == {(i, j): mask(z) for a, b in expected
                     for i, j in [(a, b), (b, a)]}
        for i, j in W:
            locks.add(i)
            assert g[z] & mask(i)
        for a in starts:
            vertices = [a, q, s, q+1]
            assert g[c] & sum(mask(i) for i in vertices) == mask(a, q+1)
            paths += 1
            # 0 absent, 1 bare spoke, 2 marked spoke. Allow any external
            # source of marks, but a copied neighbour forces a mark.
            feasible = 0
            for left, first, second, right in product(range(3), repeat=4):
                trials += 1
                if left != 1 or right != 1:
                    continue
                states = [left, first, second, right]
                if any(states[j] == 1 and states[k] and
                       L[vertices[j]] & mask(vertices[k])
                       for j in range(4) for k in range(4)):
                    continue  # copied neighbour contradicts a bare spoke
                # A safe middle pair with the site prevents restoration.
                if W[q, s] and first != 1 and second != 1 and not (first and second):
                    continue
                feasible += 1
            assert feasible == 0
    assert len(locks) == 14 and paths == 10 and trials == 810
    print(t, "locked spokes", len(locks), "paths", paths,
          "site patterns", trials)


if __name__ == "__main__":
    for size in (21, 24, 32):
        check(size)
