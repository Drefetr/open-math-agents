"""Check the edge codegree cap and degree-eight link inequalities."""

from itertools import permutations, combinations
from link9 import L


def families(a, x, k0):
    # Spokes at one end of the deleted pair. First k0 positions are shared.
    order = list(a[x]) + sorted(set(range(len(a))) - a[x] - {x})
    n = len(order)
    allm = (1 << (1 << n)) - 1
    bits = [sum(1 << m for m in range(1 << n) if m >> i & 1) for i in range(n)]
    choices = [
        (allm ^ (bits[i] & bits[j]), bits[i] | bits[j])
        for i in range(n)
        for j in range(i)
        if order[i] in a[order[j]]
    ]
    masks = {allm}
    for p, q in choices:
        masks = {m & r for m in masks for r in (p, q)}
    for k in reversed(range(k0, n)):
        masks = {(m | (m >> (1 << k))) & ((1 << (1 << k)) - 1) for m in masks}
    minimal = []
    for m in sorted(masks, key=int.bit_count):
        if not any(m & z == z for z in minimal):
            minimal.append(m)
    return minimal


def check_pair(links, k):
    F = set()
    for a in links:
        for i, h in enumerate(a):
            assert len(h) <= k
            if len(h) == k:
                F.update(families(a, i, k))
    assert F and 0 not in F
    for p in permutations(range(k)):
        perm = [sum(1 << p[i] for i in range(k) if w >> i & 1) for w in range(1 << k)]
        for m in F:
            U = [perm[w] for w in range(1 << k) if m >> w & 1]
            # A pair fails to extend iff it has both a shared 0 and a shared 1.
            bad = sum(
                1 << w for w in range(1 << k) if all(w & u and (w | u) != (1 << k) - 1 for u in U)
            )
            assert all(n & bad != n for n in F)
    print("Common neighbours excluded", k, len(F))


def check_rank():
    for a in L[:7]:
        t = sum(map(len, a)) // 2
        for k in range(9):
            for h in combinations(range(8), k):
                light = set(range(8)) - set(h)
                if all(len(a[i] & light) <= 1 and len(a[i]) <= 3 for i in light):
                    assert t <= 8 + k
    for b in range(8, 23, 2):
        assert 2 * b * 29 < 33 * b + b * b + 176
        if 2 * b * 30 >= 33 * b + b * b + 176:
            assert b in (12, 14, 16)
            assert 13 + b // 2 - 10 < 12
    assert min(sum(map(len, a)) for a in L[7:]) >= 20
    print("Rank bounds checked")


if __name__ == "__main__":
    check_pair(L, 5)
    check_pair(L[:7], 4)
    check_rank()
