"""Finite verification of Bare.md. Python 3.10+, standard library."""
from itertools import combinations

P, V, C = 24, 25, 8
GUARDS = range(17, 24)
RED, BLUE = {(0, 3), (1, 2)}, {(0, 2), (1, 3)}
ROWS = (
    (
        (4, 7, 11, 16, 17), (8, 14, 16, 18), (5, 9, 12, 19), (6, 10, 12, 20, 23),
        (8, 10, 18, 20, 23), (6, 7, 17, 20, 23), (13, 14, 18, 19), (18, 22),
        (9, 17, 19), (18, 20, 21, 23), (19, 21), (14, 15, 18, 19, 20),
        (17, 18, 21, 22), (15, 17, 20), (17, 22), (23,), (19, 20, 21, 22, 23),
    ),
    (
        (6, 7, 17), (8, 13, 18), (11, 15, 19, 21), (9, 14, 20),
        (13, 16, 20, 21), (11, 12, 19, 20, 23), (10, 13, 18, 19, 21, 22),
        (8, 9, 11, 13, 18, 20), (16, 17, 21, 22), (10, 19, 21, 22, 23),
        (11, 17, 20), (14, 22), (17, 18, 21, 22), (17, 23),
        (15, 19, 21), (20, 22, 23), (18, 23),
    ),
)


def mask(s):
    return sum(1 << i for i in s)


def independent(edges, order):
    back = [0] * order
    for i, j in edges:
        assert 0 <= i < j < order
        back[j] |= 1 << i
    out = [0]
    for j in range(order):
        out += [s | (1 << j) for s in out if not s & back[j]]
    return out


def triangles(edges, order):
    return [t for t in combinations(range(order), 3)
            if set(combinations(t, 2)) <= edges]


def base(i):
    bare = {(u, w) for u, row in enumerate(ROWS[i]) for w in row}
    bare |= {(q, P) for q in GUARDS} | {(P, V)}
    red = RED | {(0, V), (1, V)}
    blue = BLUE | {(2, V), (3, V)}
    host = bare | red | blue
    tri = triangles(host, V+1)
    assert set(tri) == {(a, b, V) for a, b in RED | BLUE}
    assert host - {e for t in tri for e in combinations(t, 2)} == bare
    assert not any(set(combinations(t, 2)) <= host for t in combinations(range(V+1), 4))
    for mark in [red, blue]:
        assert not triangles(bare | mark, V+1)
    safe = [s for s in independent(bare, V+1) if not (s >> V and s & 3 and s & 12)]
    assert len(safe) == [17659, 18550][i] and max(map(int.bit_count, safe)) == C
    print('Example', i+1, 'safe sets and cap', len(safe), C)
    return bare - {(P, V)}


def check_pair(edges, a, b, adjacent):
    graph = edges | {(u, V) for u in a} | {(u, V+1) for u in b}
    if adjacent:
        graph.add((V, V+1))
    assert not triangles(graph, V+2)
    assert max(map(int.bit_count, independent(graph, V+2))) == C


def first(edges, sign):
    top = [s for s in independent(edges, V) if s.bit_count() == C]
    pool = set()
    overflow = set()
    edits = {e for e in edges if e[0] < 4}
    assert len(edits) == 20
    for e in [None] + sorted(edits):
        sets = independent(edges - {e}, V)
        if max(map(int.bit_count, sets)) > C:
            overflow.add(e)
            continue
        assert mask(GUARDS) in sets
        pool.update(s for s in sets if not s >> P)
    assert overflow == {(0, 7), (0, 11), (0, 16), (1, 14), (1, 16),
                        (2, 9), (2, 12), (3, 10), (3, 12)}
    assert (len(top), len(pool)) == [(84, 11980), (80, 12058)][sign]
    assert all(any(not s & t for t in top) for s in pool)
    print('  Old maxima, p-free candidates, W overflows', len(top), len(pool), len(overflow))

    # Deleting an edge at p leaves p-free independent sets unchanged.
    # A pair can therefore work only if both stars contain p and are nonadjacent.
    success = set()
    for q in GUARDS:
        new = edges - {(q, P)}
        sets = independent(new, V)
        if max(map(int.bit_count, sets)) > C:
            continue
        top_new = [s for s in sets if s.bit_count() == C]
        near = [s for s in sets if s.bit_count() == C-1 and not s >> P]
        stars = [s for s in sets if s >> P and all(s & t for t in top_new)]
        # At least one neighbourhood contains q since the union must hit GUARDS.
        assert any(all((s | u) & t for t in near)
                   for s in stars if (s >> q) & 1 for u in stars)
        success.add(q)
    assert success == set(GUARDS) - ({22} if sign == 0 else set())
    print('  Successful deletions at p', sorted(success))
    check_pair(edges - {(17, P)}, [0, 1, P], [2, 3, 4, 7, 11, 16, 17, P], False)


def second(edges):
    core = [s for s in independent(edges, V) if s.bit_count() == C-1 and s >> 17 == 0]
    for q in GUARDS:
        avoids = mask(i for i, j in edges if j == q)
        assert any(not s & avoids for s in core)
        assert max(map(int.bit_count, independent(edges - {(q, P)}, V))) == C+1
    check_pair(edges, [0, 1, 4], [2, 3, 12], True)
    print('  All seven deletions at p overflow, unchanged adjacent pair succeeds')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    one, two = base(0), base(1)
    for index, link in enumerate([RED, BLUE]):
        print(['Red', 'Blue'][index])
        first(one | link, index)
        second(two | link)
