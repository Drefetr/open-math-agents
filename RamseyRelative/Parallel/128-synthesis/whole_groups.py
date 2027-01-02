"""Small checks for WholeGroups. No external dependencies."""
from itertools import combinations, product
from random import Random


def subsets(points):
    for k in range(len(points)+1):
        for picked in combinations(sorted(points), k):
            yield set(picked)


def loss(records, available):
    # Pay exterior points, then the pivots still incident with live records.
    return min(len(z) + sum(any(edge <= (available-z) for edge in row)
                            for row in records)
               for z in subsets(available))


def all_projections(left, right):
    for choice in product(*[sorted(e) for e in left+right]):
        l, r = choice[:len(left)], choice[len(left):]
        if not any(x != y for x in l for y in r):
            return False
    return True


def path_check():
    path = set('abcd')
    edges = [set(e) for e in ('ab', 'bc', 'cd')]
    edges += [{ 'x', v} for v in path] + [{'y', v} for v in 'bc']
    for tip, ends in zip('uvw', ('ab', 'bc', 'cd')):
        edges.extend([{tip, v} for v in ends])
    vertices = set.union(*edges)
    assert not any(all(set(e) in edges for e in combinations(q, 2))
                   for q in combinations(vertices, 4))
    lists = [[e for e in edges if e <= path and all({pivot, x} in edges for x in e)]
             for pivot in 'xy']
    assert all(any(all({z, v} in edges for v in e) for z in vertices-path-set('xy'))
               for e in lists[0])
    assert not any(a.isdisjoint(b) for a in lists[0] for b in lists[1])
    assert all_projections(*lists)
    assert all(loss(lists, u) < 2 for u in subsets(path) if u != path)
    # Every subfamily, including empty lists.
    for a in subsets(set(range(len(lists[0])))):
        for b in subsets(set(range(len(lists[1])))):
            sub = [[lists[i][k] for k in ids] for i, ids in enumerate([a, b])]
            assert all_projections(*sub) == (loss(sub, path) == 2)


def check_packing():
    rng = Random(151)
    exterior = set(range(8))
    # Every pair blocker belongs to the same triangle-free graph on T.
    pool = [{x} for x in exterior] + [{x, y} for x in range(4) for y in range(4, 8)]
    for _ in range(80):
        rows = [rng.sample(pool, rng.randrange(4)) for _ in range(12)]
        d = len(rows) - loss(rows, exterior)
        available = exterior.copy()
        chosen = []
        for i in range(0, len(rows), 2):
            pair = rows[i:i+2]
            if loss(pair, available) < 2:
                continue
            u = next(x for x in subsets(available) if len(x) <= 4 and loss(pair, x) == 2)
            selected = [[e for e in r if e <= u] for r in pair]
            assert all_projections(*selected)
            available -= u
            chosen.append(u)
        assert len(rows)//2-d <= len(chosen)+sum(map(len, chosen))
        assert sum(map(len, chosen)) == len(exterior-available)


if __name__ == '__main__':
    path_check()
    check_packing()
    print('WholeGroups checks passed')
