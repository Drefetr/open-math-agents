"""Integer certificate using the centre budget and reversed incidence counts."""
from collections import Counter
from triangleNine import L, catalog


# Indexed by edge codegree p and number j of common nines.
COST = {2: (2, 3, 2), 3: (13, 13, 9, 8), 4: (10, 17, 16, 15, 8)}


def main():
    count = Counter()
    for i, n, t, s, mask in catalog():
        if n - s > 5 - (n == 8) or n == 9 and 2*t - s > 20:
            continue
        g = L[i]
        nine = {x for x in range(n) if mask >> x & 1}
        bound = 92 if n == 8 else 176
        slots = Counter()
        for x, h in enumerate(g):
            p = len(h)
            j = len(h & nine)
            if x not in nine:
                if n == 9:
                    bound -= COST[p][j]
                continue
            z = {y for y in range(n) if y != x and y not in h and not g[y] & h}
            w = len(z) - sum(len(g[y] & z) for y in z) // 2
            assert w >= 0
            if n == 8:
                bound += COST[p][j]
                continue
            if p == 2 or p == j == 3:
                slots[p] += 1
                if w > 0:
                    bound += 11 if p == 2 else 1
        if n == 9:
            d = 20 - 2*t + s
            bound -= 11*min(d, slots[2]) + min(d, slots[3])
        assert 12*t <= bound, (i, mask, t, bound)
        count[n] += 1
        count[n, 'tight'] += (12*t == bound)
    for n in (8, 9):
        print(n, 'marked links', count[n], 'tight', count[n, 'tight'])
    assert (count[8], count[8, 'tight'], count[9], count[9, 'tight']) == (388, 50, 3843, 27)
    upper = 5*92 + 18*176
    lower = 12*3*(92 + 18//2)
    assert upper < lower
    print('Twelve times sum of link sizes at most', upper, 'and at least', lower)


if __name__ == '__main__':
    main()
