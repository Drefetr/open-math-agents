"""Light finite checks for GroupedReturns, no external dependencies."""
from itertools import combinations, product
from random import Random


def subsets(s):
    for r in range(len(s)+1):
        for a in combinations(sorted(s), r):
            yield set(a)


def control(b, m):
    pivots = {f'{side}{i}' for i in range(b) for side in 'ab'}
    roots = [{f'{side}{i}' for i in range(m)} for side in 'XY']
    adj = {}

    def join(x, y):
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)

    for x in roots[0]:
        for y in roots[1]:
            join(x, y)
    for p in pivots:
        for r in '01':
            join(p, p+r)
            join('z'+p, p+r)
        for x in roots[int(p[0] == 'b')]:
            join(p, x)
    for x in set.union(*roots):
        join(x, 'f'+x)
        join('f'+x, 'g'+x)
    assert all(not adj[x] & adj[y] for x in adj for y in adj[x])
    w = set(adj) - pivots
    for x in set.union(*roots):
        forced = {v for v in w if v not in adj[x] and not (adj[v] & (w-adj[x]))}
        assert forced == {x, 'g'+x}
    # All root choices, including the empty trace. All other components
    # are disjoint, and the choice of private points maximizes each star.
    rows = [{p+d for p in pivots if p[1:] == str(i) for d in '01'}
            for i in range(b)]
    for side in roots:
        for s in subsets(side):
            assert 4*b+2*m+len(s) <= 4*b+3*m
            for requested in subsets(set(range(b))):
                t = s | set().union(*(rows[i] for i in set(range(b))-requested))
                free = {p for p in pivots if not adj[p] & t}
                assert all({f'a{i}', f'b{i}'} & free for i in requested)
                assert len(free) >= len(requested)


def matching(groups, projected):
    # Minimum number of pivots omitted plus endpoints removed.
    return min(len(groups-z) + len(set().union(*(projected[p] for p in z)))
               for z in subsets(groups))


def pair_check():
    # Opposite edges on a square are disjoint. Every active pair comes
    # from this triangle-free graph, with singleton blockers allowed.
    universe = [{i} for i in range(4)] + [{i, (i+1) % 4} for i in range(4)]
    rng = Random(100)
    for _ in range(200):
        left, right = [rng.sample(universe, rng.randrange(5)) for _ in range(2)]
        lists = left + right
        possible = bool(left and right and any(not x & y for x, y in combinations(lists, 2)))
        loss = min(len(y)+sum(any(not y & f for f in row) for row in (left, right))
                   for y in subsets(set(range(4))))
        assert possible == (loss == 2)


def discard():
    rng = Random(322)
    pivots = set(range(6))
    blocks = [{0, 1}, {2, 3}, {4, 5}]
    for _ in range(40):
        records = [(p, rng.sample(range(6), rng.choice([1, 2]))) for p in pivots]
        records += [(rng.randrange(6), [rng.randrange(6)]) for _ in range(3)]

        def gain(a):
            return max(sum(all(p != q or drop.intersection(f) for q, f in records)
                           for p in a)-len(drop) for drop in subsets(set(range(6))))

        d = gain(pivots)
        left = {0, 1, 2}
        for j in subsets({0, 1, 2}):
            if j and len(j) <= 2 and j <= left and gain(set.union(*(blocks[i] for i in j))):
                left -= j
        assert len(left) >= 3-2*d
        for picks in product(*(f for p, f in records)):
            projection = {p: set() for p in pivots}
            for (p, f), x in zip(records, picks):
                projection[p].add(x)
            assert matching(pivots, projection) >= 6-d
            for j in subsets(left):
                if j and len(j) <= 2:
                    assert matching(set.union(*(blocks[i] for i in j)), projection) == 2*len(j)


if __name__ == '__main__':
    control(2, 9)
    control(4, 3)
    pair_check()
    discard()
    print('GroupedReturns checks passed')
