"""Triangle-free graphs leaving two uncut edges on every cut have at least ten edges."""
from itertools import combinations_with_replacement, combinations
if not __debug__:
    raise RuntimeError("Assertions required")


def test(degrees):
    n = len(degrees)
    g = [0]*n

    def extend(i):
        if i == n:
            # Fix the last position outside the first side.
            for side in range(1 << (n-1)):
                if sum((m & (side if (side >> j) & 1 else ~side)).bit_count()
                       for j, m in enumerate(g)) <= 2:
                    return 1
            raise AssertionError((degrees, g))
        left = degrees[i] - g[i].bit_count()
        allowed = [j for j in range(i+1, n) if g[j].bit_count() < degrees[j]
                   and not g[i] & g[j]]
        count = 0
        for pick in combinations(allowed, left):
            for j in pick:
                g[i] |= 1 << j
                g[j] |= 1 << i
            if all(degrees[j]-g[j].bit_count() <= n-i-2 for j in range(i+1, n)):
                count += extend(i+1)
            for j in pick:
                g[i] ^= 1 << j
                g[j] ^= 1 << i
        return count

    return extend(0)


for n in range(3,10):
    count = sum(test(d) for d in combinations_with_replacement(range(2,n), n)
                if sum(d) <= 18 and sum(d) % 2 == 0)
    assert count == (0,3,13,101,872,6555,24696)[n-3]
    print(n,"short link completions",count)
