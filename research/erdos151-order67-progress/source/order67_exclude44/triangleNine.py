"""Three-corner extension at a triangle with two degree-eight corners."""
import csv
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from endpoint44 import L


def minimal(masks):
    result = []
    for m in sorted(masks, key=int.bit_count):
        if m and not any(z & m == z for z in result):
            result.append(m)
    return tuple(result)


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def projections(g, x, y):
    # Link at a triangle corner with the other two positions x,y.
    # First the neighbours of x, then those of y, omitting x and y.
    assert y in g[x] and not g[x] & g[y]
    order = sorted(g[x] - {y}) + sorted(g[y] - {x})
    k = len(order)
    order += sorted(set(range(len(g))) - set(order) - {x, y})
    n = len(order)
    assert n == len(g) - 2
    all_spokes = (1 << (1 << n)) - 1
    ones = [sum(1 << j for j in range(1 << n) if j >> i & 1) for i in range(n)]
    possible = {all_spokes}
    for i in range(n):
        for j in range(i):
            if order[i] in g[order[j]]:
                cond = ones[i] | ones[j], all_spokes ^ (ones[i] & ones[j])
                possible = {m & p for m in possible for p in cond}
    # Project each family separately onto the first k spokes.
    for i in reversed(range(k, n)):
        possible = {(m | (m >> (1 << i))) & ((1 << (1 << i)) - 1) for m in possible}
    return minimal(possible)


@lru_cache(None)
def light(a, b):
    # All identifications, independently on the two disjoint groups.
    choices = set()
    for g in L[:7]:
        assert len(g) == 8
        for x, N in enumerate(g):
            for y in N:
                if (len(N) - 1, len(g[y]) - 1) != (a, b):
                    continue
                F = projections(g, x, y)
                for p in permutations(range(a)):
                    for q in permutations(range(a, a + b)):
                        perm = [1 << sum(1 << t for j, t in enumerate(p + q) if w >> j & 1)
                                for w in range(1 << (a + b))]
                        choices.update(sum(perm[w] for w in bits(m)) for m in F)
    return minimal(choices)


def allowed(x, y, k):
    # Bit i says this triangle edge can take colour i.
    return int(x | y == (1 << k) - 1) + 2 * int(x & y == 0)


@lru_cache(None)
def forbidden(f, g, a, b, c):
    # Common groups are A on vx, B on xy and C on vy.
    # Spoke strings at v,x,y are on AC, AB and BC respectively.
    bad = (1 << (1 << (b + c))) - 1
    for v in bits(f):
        for x in bits(g):
            vx = allowed(v & ((1 << a) - 1), x & ((1 << a) - 1), a)
            if not vx:
                continue
            for y in bits(bad):
                xy = allowed(x >> a, y & ((1 << b) - 1), b)
                vy = allowed(v >> a, y >> b, c)
                if xy and vy and vx | xy | vy == 3:
                    bad ^= 1 << y
            if not bad:
                return 0
    return bad


def impossible(g, x, y):
    a, c = len(g[x]) - 1, len(g[y]) - 1
    root = projections(g, x, y)
    # The 8-8 edge xy has codegree two or three.
    for b in (1, 2):
        for f in root:
            for h in light(a, b):
                z = forbidden(f, h, a, b, c)
                if z and any(m & z == m for m in light(b, c)):
                    return False
    return True


def catalog():
    forced = {i: set(X) for i, t, *X in
              (map(int, line.split()) for line in list(open('endpoint44.txt'))[1:-1])}
    for i, g in enumerate(L):
        if max(map(len, g)) > 4:
            continue
        n = len(g)
        t = sum(map(len, g)) // 2
        H = forced[i] if n == 9 else {x for x, N in enumerate(g) if len(N) == 4}
        must = sum(1 << x for x in H)
        pairs = [(1 << x) | (1 << y) for x, N in enumerate(g) for y in N if x < y
                 and x not in H and y not in H and impossible(g, x, y)]
        for m in range(1 << n):
            if must & m != must or not all(p & m for p in pairs):
                continue
            if n == 8 and any(sum(not (m >> j & 1) for j in N) > 1
                              for x, N in enumerate(g) if not (m >> x & 1)):
                continue
            yield i, n, t, m.bit_count(), m


@lru_cache(None)
def totals(spaces):
    """Maximum sum of link sizes for each total number of neighbouring nines."""
    if not spaces:
        return {0: 0}
    result = {}
    for x, t in totals(spaces[:-1]).items():
        for h, u in spaces[-1]:
            result[x + h] = max(result.get(x + h, -1), t + u)
    return result


def upper(b, s, t, profiles, steps):
    """Stop when rank is attainable in this relaxation."""
    a = 23 - b
    r8, r9 = a - (9 - s), b - 1 - s
    choices8 = tuple(sorted({(h, u) for n, u, h in profiles if n == 8
                             and h <= b - 1 and n - h < a}))
    choices9 = tuple(sorted({(h, u) for n, u, h in profiles if n == 9
                             and h <= b - 2 and n - h <= a and u - h <= t - s}))
    rest = (choices8,) * r8 + (choices9,) * r9
    best = 0
    for i, m in sorted(profiles[9, t, s]):
        adjacent = []
        for x, N in enumerate(L[i]):
            d = 8 + (m >> x & 1)
            p = len(N)
            j = sum(m >> y & 1 for y in N)
            possible = tuple(sorted((h, u) for h, u in steps[d, p, j]
                                    if (d == 8 or u - h <= t - s)
                                    and 0 <= h - j - 1 <= r9 and 0 <= d - h - p + j <= r8))
            if not possible:
                break
            adjacent.append(possible)
        else:
            best = max(best, t + totals(rest + tuple(sorted(adjacent))).get(9 * b - s, -1000))
            if best >= 3 * (92 + b // 2):
                break
    return best


def main():
    profiles = defaultdict(set)
    steps = defaultdict(set)
    for i, n, t, h, m in catalog():
        profiles[n, t, h].add((i, m))
        for x, N in enumerate(L[i]):
            if m >> x & 1:
                j = sum(m >> y & 1 for y in N)
                steps[n, len(N), j].add((h, t))
    minima = [min(h for n, t, h in profiles if n == 9 and t == u) for u in range(10, 17)]
    print('Minimum nine neighbours for t = 10 through 16', *minima, file=sys.stderr)
    assert minima == [1, 2, 1, 2, 1, 3, 5]
    with open('domainContact35.csv') as f:
        header, *rows = csv.reader(f)
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(header)
    counts = Counter()
    rank = []
    local = 0
    for r in rows:
        if r[0] == 'max9':
            b, s, t = int(r[3]), int(r[8]), int(r[9])
            if (9, t, s) not in profiles:
                local += 1
                continue
            u = upper(b, s, t, profiles, steps)
            if u < 3 * (92 + b // 2):
                rank.append((b, s, t, u))
                continue
            counts[int(r[-1])] += 1
        out.writerow(r)
    print('Excluded locally', local, 'and by rank', rank, file=sys.stderr)
    print('Survivors by e', sorted(counts.items()), file=sys.stderr)
    assert local == 48
    assert rank == [(12, 1, 10, 292), (14, 2, 10, 296), (16, 3, 10, 296)]
    assert counts == {35: 23, 36: 36, 37: 30, 38: 22, 39: 13, 40: 6}


if __name__ == '__main__':
    main()
