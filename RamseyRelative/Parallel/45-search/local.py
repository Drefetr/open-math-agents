"""Local masks only. No ambient sender or claim of exhaustive host search."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from instance import require


def masks(n):
    return [frozenset(j for j in range(n) if i >> j & 1) for i in range(1 << n)]


def switch():
    # 31 Two §2. Use the actual 13-point switch, with no blowup.
    edges = {frozenset((i, (i+d) % 13)) for i in range(13) for d in (1, 5)}
    X, Y = set(range(6, 13, 2)), set(range(7, 12, 2))
    cost = {A: sum(e <= A for e in edges) for A in masks(13)}
    stable = [A for A, k in cost.items() if not k]
    require(max(map(len, stable)) == 4, 'switch cap')
    tops = [t for t in stable if len(t) == 4]
    pure = [t for t in tops if not t & X or not t & Y]
    require(all(t & (X | Y) for t in tops), 'mixed lists')
    avoid = [r for r in cost if all(r & t for t in pure)]
    best = min(cost[r] for r in avoid)
    R = frozenset((1, 4, 7, 8, 10, 11))
    require(R in avoid and best == cost[R] == 2, 'switch hit')
    print('31 masks stable tops pure cost<=1 best', len(cost), len(stable), len(tops),
          len(pure), sum(k <= 1 for k in cost.values()), best)


def projection():
    # Only the two compulsory class projections of a row are modelled.
    # Count ordered pairs of nonempty subsets by the unequal pairs they need.
    m = 5
    pairs = [(A, B, {(a, b) for a in A for b in B if a != b})
             for A, B in product(masks(m)[1:], repeat=2)]
    cross = [(i, j) for i in range(m) for j in range(m) if i != j]
    stats = Counter()
    for cost in range(3):
        for edit in combinations(cross, cost):
            possible = [(a, b) for a, b, need in pairs if need <= set(edit)]
            stats['edit'] += 1
            stats['allowed'] += len(possible)
            # No free labels. A singleton would miss its target completion.
            for a, b in possible:
                if min(len(a), len(b)) >= 2:
                    require(a == b and len(a) == cost == 2 and set(edit) ==
                            {(p, q) for p in a for q in b if p != q}, 'reciprocal')
                    stats['reciprocal'] += 1
            if cost > 1:
                continue
            # Two free labels as in 32. Private singleton excluded.
            valid = [(a, b) for a, b in possible
                     if all(len(x) != 1 or x <= {0, 1} for x in (a, b))]
            for rows in combinations_with_replacement(valid, 3):
                stats['triple'] += 1
                require(any(x == y and len(x) == 1
                            for p, q in combinations(rows, 2) for x, y in zip(p, q)),
                        'no repeated singleton')
    require(stats['reciprocal'] == 10, 'missed reciprocal choice')
    print('32 and Walk m=5', dict(stats))


def path():
    # Labels 0 and 2 are prescribed. In the reselected triple 2 becomes X, 7 is Y.
    E = {(3, 4), (4, 5), (5, 6)}
    zero = {(0, 1), (0, 6)}
    for name, n, additions in [
        ('keep pair', 7, {(1, 2), (2, 3)}),
        ('keep zero', 8, {(1, 2), (2, 5), (2, 7), (3, 7), (6, 7)})
    ]:
        edges = E | zero | additions
        require(not any(set(combinations(T, 2)) <= edges
                        for T in combinations(range(n), 3)), 'local triangle')
        stable = [s for s in masks(n) if not any(s.issuperset(e) for e in edges)]
        require(max(map(len, stable)) == 3, 'local rank')
        tops = [t for t in stable if len(t) == 3]
        if n == 7:
            require(all(any(not t & s for t in tops) for s in stable), 'unblocked C7')
        print('Retention', name, 'stable tops', len(stable), len(tops))


if __name__ == '__main__':
    switch()
    projection()
    path()
