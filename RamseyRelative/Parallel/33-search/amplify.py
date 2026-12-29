"""Exhaust the eleven-vertex graph used in Amplify.md."""
from itertools import combinations


def require(test):
    if not test:
        raise ValueError('failed module check')


edges = [(0, 7), (5, 7), (0, 8), (3, 10), (2, 5), (6, 10), (6, 8),
         (2, 8), (0, 4), (0, 3), (2, 3), (3, 9), (7, 10), (5, 9),
         (1, 7), (1, 4), (5, 6), (1, 6), (8, 9), (2, 4), (1, 9)]
R = {4, 9, 10}
D = {3, 5}
B = {2, 6}


def independent(points):
    return all(a not in points or b not in points for a, b in edges)


def main():
    require(len(set(edges)) == 21 and all(0 <= a < b < 11 for a, b in edges))
    require(all(not all(p in edges for p in combinations(t, 2))
                for t in combinations(range(11), 3)))
    require(all(map(independent, (R, D, B))) and len(R | D | B) == 7)
    sets = [{j for j in range(11) if mask & (1 << j)} for mask in range(1 << 11)]
    allowed = [s for s in sets if independent(s)]
    require(max(map(len, allowed)) == 4)
    tops = [s for s in allowed if len(s) == 4]
    require(len(tops) == 12)
    off = [s for s in allowed if not s & R]
    print('module n edges independent maximum maxima off-R', 11, len(edges),
          len(allowed), 4, len(tops), len(off))
    for t in tops:
        require(t & (D | B))
        pairs = [(x, y) for x in sorted(t-R-D) for y in sorted(t-R-B) if x != y]
        require(pairs)
        print('maximum', *sorted(t), 'arc sources', *pairs[0])
    for e in sorted(B):
        require(all(any(not t & (s | {e}) for t in tops) for s in off))
        print('singleton', e, 'projections blocked', len(off))


if __name__ == '__main__':
    main()
