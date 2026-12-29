"""Necessary local patterns at 18 and 19 marked link incidences. Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product

# Links A0,A1 versus D0,D1 with sign 1^i^j on Ai Dj.
# At w, order the opposite links by *missing* sign k=0,1.
# Each marked neighbour has type (colour at w, colours at c0,c1).
# A spoke to ck is marked if present, -1 denotes absence.
TYPES = tuple((s, a, b) for s, a, b in product(range(2), (-1, 0, 1), (-1, 0, 1))
              if not (s == a == 1 or s == b == 0))
FOUR = ((0, 0, -1), (0, 1, -1), (1, -1, 0), (1, -1, 1))


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


@cache
def patterns(p):
    """List graph and both lists of independent covers on this neighbourhood."""
    n = len(p)
    if not all(any(t[0] == t[s+1] == s for t in p) for s in (0, 1)):
        return ()  # original row already outside on some sign
    pairs, choices = [], []
    for i, j in combinations(range(n), 2):
        if any(p[i][k] >= 0 and p[j][k] >= 0 for k in (1, 2)):
            continue  # K4 with w and common opposite link
        pairs.append((i, j))
        choices.append([-1] + [s for s in (0, 1) if not p[i][0] == p[j][0] == s])
    # A legal mask selects no pair of colour s and meets every opposite pair.
    # Use one bit per mask. Precompute the allowed masks for each edge.
    masks = range(1 << n)
    all_ok = (1 << len(masks)) - 1
    good = [[sum(1 << m for m in masks if bool(m & (1 << i)) + bool(m & (1 << j)) != 2*t)
             for t in (0, 1)] for i, j in pairs]
    outside = [sum(1 << m for m in masks if all(s not in p[i][1:] for i in bits(m)))
               for s in (0, 1)]
    out = []
    for colours in product(*choices):
        adj = [0] * n
        ok = [all_ok, all_ok]
        for k, t in enumerate(colours):
            if t < 0:
                continue
            i, j = pairs[k]
            if adj[i] & adj[j]:
                break  # triangle in an ambient neighbourhood
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            ok[t] &= good[k][1]
            ok[1-t] &= good[k][0]
        else:
            if any(ok[s] & outside[s] for s in (0, 1)):
                continue
            edges = tuple((i, j, t) for (i, j), t in zip(pairs, colours) if t >= 0)
            out.append((edges, tuple(tuple(bits(ms)) for ms in ok)))
    return tuple(out)


def projection(p, k):
    return sorted((t[0], t[k+1]) for t in p if t[k+1] >= 0)


def compatible(a, d, k):
    return projection(a, k) == sorted((y, x) for x, y in projection(d, k))


def profiles(size):
    # A0 always has four contacts. A1 has size 4 or 5.
    # D0 has size 6 or 5 respectively, D1 always has size 5.
    ds = []
    for j, n in enumerate((10-size, 5)):
        ds.append([d for d in combinations_with_replacement(TYPES, n)
                   if compatible(FOUR, d, j)
                   and (size != 4 or compatible(FOUR, d, 1-j))
                   and patterns(d)])
    for a in ([FOUR] if size == 4 else combinations_with_replacement(TYPES, 5)):
        partners = [[d for d in pool if compatible(a, d, 1-j)]
                    for j, pool in enumerate(ds)]
        if all(partners) and patterns(a):
            for d, e in product(*partners):
                yield FOUR, a, d, e


def bijections(a, d, k):
    left = [i for i, t in enumerate(a) if t[k+1] >= 0]
    right = [i for i, t in enumerate(d) if t[k+1] >= 0]
    assert len(left) == len(right)
    for order in permutations(right):
        if all((a[i][0], a[i][k+1]) == (d[j][k+1], d[j][0])
               for i, j in zip(left, order)):
            yield tuple(zip(left, order))


def labelings(ps):
    # No surviving A-profile touches both D's at one label. A D-label
    # touching both A's must be identified across their two lists.
    assert all(-1 in t[1:] for p in ps[:2] for t in p)
    pairs = list(product(range(2), repeat=2))
    for maps in product(*(bijections(ps[i], ps[2+j], i ^ j) for i, j in pairs)):
        labels = [[0] * len(p) for p in ps]
        for (i, j), match in zip(pairs, maps):
            for a, d in match:
                z = 1 << (6*j + d)
                labels[i][a] = labels[2+j][d] = z
        yield tuple(map(tuple, labels))


@cache
def options(p, labels):
    # Only cross contacts affect disjointness or coverage of common
    # contacts. Private marked contacts can overlap on the same shore.
    project = [sum(labels[i] for i in bits(m)) for m in range(1 << len(p))]
    return [(edges, tuple(tuple(sorted({project[m] for m in ms})) for ms in lists))
            for edges, lists in patterns(p)]


@cache
def repairs(a, b, d, e, full, loss=0):
    # X,Z chosen from a,b. U,W from d,e. Y from d or e, T from a or b.
    for x, z in product(a, b):
        h = x | z
        ys = [y for y in d+e if not y & h]
        if not ys:
            continue
        for u, w in product(d, e):
            if (full & ~(h | u | w)).bit_count() > loss:
                continue
            if any(not t & (u | w | y) for t in a+b for y in ys):
                return True
    return False


@cache
def cycle(edges, n, alternating=False):
    colours = {(a, b): t for i, j, t in edges for a, b in ((i, j), (j, i))}
    for perm in permutations(range(1, n)):
        path = (0,) + perm + (0,)
        seq = [colours.get(pair, -1) for pair in zip(path, path[1:])]
        if -1 not in seq and (not alternating or all(seq[i] != seq[i-1] for i in range(n))):
            return True
    return False


def check(size):
    counts = Counter()
    for ps in profiles(size):
        for labels in labelings(ps):
            full = sum(sum(row) for row in labels[2:])
            pools = [options(p, row) for p, row in zip(ps, labels)]
            for data in product(*pools):
                good = tuple(repairs(*(rows[s] for _, rows in data), full) for s in (0, 1))
                counts[good] += 1
                if not all(good):
                    assert all(repairs(*(rows[s] for _, rows in data), full, 1) for s in (0, 1))
                if any(good):
                    continue
                edges = [e for e, _ in data]
                if size == 4:
                    assert cycle(edges[2], 6)
                    assert sorted(t[0] for t in ps[2] if t[1:] == (-1, -1)) == [0, 1]
                    assert any(cycle(e, 4, True) for e in edges[:2])
                else:
                    assert any(len(e) == 5 and cycle(e, 5) for e in edges[2:])
                    assert not (set(labels[0]) & set(labels[1]) - {0})
                    cells = sorted(len(projection(p, k)) for p in ps[:2] for k in (0, 1))
                    assert cells in ([1, 2, 2, 2], [2, 2, 2, 2])
    print(f'4+{size} vs {10-size}+5:', counts.total(),
          *(counts[x] for x in ((True, True), (True, False), (False, True), (False, False))))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(5):
        p = [a for a in combinations_with_replacement(TYPES, n) if patterns(a)]
        assert p == ([FOUR] if n == 4 else [])
    print('four-contact profile', FOUR, 'patterns', len(patterns(FOUR)))
    five = [a for a in combinations_with_replacement(TYPES, 5)
            if all(compatible(FOUR, a, k) for k in (0, 1)) and patterns(a)]
    # At equality each five-link can use just its missing cell plus bares.
    assert five
    for a in five:
        assert all(-1 in t[1:] for t in a)
        for _, options_at_link in patterns(a):
            for s in (0, 1):
                assert sum(1 << i for i,t in enumerate(a) if t[s+1] >= 0) in options_at_link[s]
    print('opposite two fours, five-contact profiles', len(five),
          'patterns', sum(len(patterns(a)) for a in five))
    print('total, both signs, sign 0 only, sign 1 only, unresolved')
    check(4)
    check(5)
    print('loss at most one verified on each sign of every tuple')
