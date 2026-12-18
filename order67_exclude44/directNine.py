"""Direct centre and incidence certificate for all populations through 18 nines."""
from collections import Counter
import sys
if not __debug__:
    raise RuntimeError('Assertions are required')
sys.path.insert(0, '../order67_exchange45')
from link9 import L

PRICE = {2: (0, 0, 0), 3: (4, 3, 2, 2), 4: (4, 4, 4, 4, 2)}


def upper(g, heavy):
    n = len(g)
    t = sum(map(len, g)) // 2
    cut = 0
    weight = 0
    A, B = Counter(), Counter()
    for x, N in enumerate(g):
        p = len(N)
        if (x in heavy) != (n == 9):
            cut += PRICE[p][len(N & heavy)]
        if x in heavy:
            z = {y for y in range(n) if y != x and y not in N and not g[y] & N}
            w = len(z) - sum(len(g[y] & z) for y in z) // 2
            assert w >= 0
            weight += w
            if n == 9:
                A[p] += 1
                B[p] += int(w > 0)
    if n == 8:
        return 12 + cut + 2 * weight
    d = 20 - 2 * t + len(heavy)
    assert d >= 0
    return 30 - cut + 2 * (weight - d) + B[2] - min(d, A[2])


def main():
    results = Counter()
    assert len(L) == 68
    for g in L:
        if max(map(len, g)) > 4:
            continue
        n = len(g)
        t = sum(map(len, g)) // 2
        assert n in (8, 9) and min(map(len, g)) >= 2
        if n == 9:
            assert t <= 16 and (t < 16 or min(map(len, g)) >= 3)
        for m in range(1 << n):
            J = {x for x in range(n) if m >> x & 1}
            if n == 9 and 2 * t - len(J) > 20:
                continue
            if n == 8 and any(len(N) > 3 or len(N - J) > 1
                              for x, N in enumerate(g) if x not in J):
                continue
            limit = upper(g, J)
            assert 2 * t <= limit
            results[n] += 1
    assert results == {8: 537, 9: 10712}
    print('Checked marked links', sorted(results.items()))
    for b in range(8, 19, 2):
        total = 12 * (23 - b) + 30 * b
        needed = 6 * (92 + b // 2)
        print(b, total, needed)
        assert total < needed


if __name__ == '__main__':
    main()
