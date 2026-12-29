"""Verify the row tables and the P4 attachment. Run with Python 3.12 and assertions."""
from hashlib import sha1
from itertools import combinations, product
import json
from pathlib import Path
import sys

SITES = 'xyzuvwt'
EDGES = 'xy yz xv zv yt uv vw wt tu'.split()
MASKS = [''.join(t) for k in range(8) for t in combinations(SITES, k)
         if all(not (a in t and b in t) for a, b in EDGES)]
assert len(MASKS) == 27 and max(map(len, MASKS)) == 4


def masks(rows, bound):
    """bound returns the guaranteed minimum exterior loss from b."""
    assert len(rows) == 7
    for a, b in EDGES:
        assert rows[a].isdisjoint(rows[b]), (a, b, rows)
    for mask in MASKS:
        covered = set().union(*(rows[i] for i in mask))
        assert bound(covered) >= len(mask)-1, (mask, rows, covered)


def symbolic():
    # Letters name sets, not points, except h, f, g. Lowercase a labels N_K(d).
    # B,D hit K maxima. C,F are the open neighbourhoods within the neutrals.
    def two(t):
        k = int(bool(t & set('BD')))
        k0 = int(set('Ba') <= t)
        out = k + int(set('Cf') <= t) + int(set('Fg') <= t)
        inside = k0 + int('C' in t) + int('F' in t)
        return out if 'h' in t else min(out, inside)

    masks(dict(zip(SITES, map(set, 'BC h af BF D Bg C'.split()))), two)
    # B is on M, A on K, f,C on U. P,Q denote the two colours.
    for where, table in [
        ('M', ['h', '', 'Af', 'ACP', 'B', 'ACQ', 'B']),
        ('K', 'PB C Qh CB A fB Ph'.split()),
        ('U', 'h f AB PB C QB A'.split()),
    ]:
        def loss(t):
            out = set()
            if 'B' in t:
                out.add('M')
            if 'A' in t:
                out.add('K')
            if set('Cf') <= t:
                out.add('U')
            if set('PQ') <= t:
                out.add(where)
            inside = out - {'K'}
            if 'C' in t:
                inside.add('U')
            return len(out) if 'h' in t else min(len(out), len(inside))

        # A colour on U may contain f. Only compare row labels where their
        # disjointness is guaranteed. Even f in both colours is harmless here.
        rows = dict(zip(SITES, map(set, table)))
        masks(rows, loss)
        if where == 'U':
            for i in 'uw':
                rows[i].add('f')
            masks(rows, loss)
    print(f"symbolic: 4 mixed tables, {len(MASKS)} independent masks each")


def adjacency(vertices, edges):
    n = {i: set() for i in vertices}
    for u, v in edges:
        n[u].add(v)
        n[v].add(u)
    return n


def safe_proof(n, triples, path):
    # Preorder certificate. A branch fixes one vertex both ways. A leaf
    # records disjoint conflicts in the remaining set. A selected third
    # point makes its two triangle partners a conflict.
    data = iter(bytes.fromhex(path.read_text()))
    edges = {tuple(sorted((i, j))) for i in n for j in n[i]}
    counts = [0, 0]

    def verify(pool, need, conflicts):
        v = next(data)
        if v == 255:
            counts[0] += 1
            unused = set(pool)
            for _ in range(max(0, len(pool) - need + 1)):
                a, b = next(data), next(data)
                assert a in unused and b in unused and (a, b) in conflicts
                unused.difference_update((a, b))
            return
        counts[1] += 1
        assert v in pool and need > 0
        verify(pool-{v}, need, conflicts)
        left = pool-{v}-{x for x in pool if tuple(sorted((x, v))) in conflicts}
        new = {tuple(sorted(t-{v})) for t in triples if v in t}
        verify(left, need-1, conflicts | new)

    verify(set(range(60)), 23, edges)
    assert next(data, None) is None
    print("base safety proof: leaves, branches", *counts)


def subsets(n, pool, k):
    if k == 0:
        yield frozenset()
        return
    left = set(pool)
    while len(left) >= k:
        x = max(left, key=lambda v: (len(left & n[v]), v))
        left.remove(x)
        for tail in subsets(n, left - n[x], k-1):
            yield tail | {x}


def independent(n, points):
    return all(not (points & n[x]) for x in points)


def components(n, pool):
    pool = set(pool)
    while pool:
        group = {min(pool)}
        while more := (set().union(*(n[x] for x in group)) & pool) - group:
            group |= more
        pool -= group
        yield group


def fixture(raw):
    blob = b'blob %d\0' % len(raw) + raw
    assert sha1(blob).hexdigest() == '59500382766b81f5c2e2849ece02699ba4cdd577'
    base = json.loads(raw)
    vertices = set(range(64))
    P = vertices - set(range(6))
    edges = set(map(tuple, base['edges'])) | {
        (60, 61), (61, 62), (62, 63), (2, 60), (4, 63), (14, 61)}
    marked = {(x, y): i for x, y, i in base['sign']}
    n = adjacency(vertices, edges)
    triples = [set(t) for t in combinations(range(64), 3)
               if set(combinations(t, 2)) <= edges]
    assert all(max(t) < 60 for t in triples)
    assert set(marked) == set().union(*(set(combinations(sorted(t), 2))
                                       for t in triples))
    for t in triples:
        assert not set.intersection(*(n[x] for x in t))
        assert {marked[e] for e in combinations(sorted(t), 2)} == {0, 1}
    assert n[0] == {1, 2, 3, 4, 5} and (0, 1) not in marked
    assert all((0, x) in marked for x in range(2, 6))
    assert (2, 3) not in edges and (4, 5) not in edges
    assert [marked[x, y] for x in (2, 3) for y in (4, 5)] in (
        [0, 1, 1, 0], [1, 0, 0, 1])
    bare = adjacency(vertices, edges - set(marked))
    safe_proof(bare, triples, Path(__file__).with_name('base.hex'))
    # Base safe <=22. The path contributes <=2 via its two disjoint bare edges.
    # The following tops take the root to reach 24.
    for sign in (0, 1):
        j = adjacency(vertices, [e for e in edges if marked.get(e, sign) == sign])
        top, near, low = [list(subsets(j, P, k)) for k in (23, 22, 21)]
        assert top and independent(j, top[0] | {0})
        print(f"sign {sign}: ranks", len(top), len(near), len(low))
        for x in (2, 4):
            old = (j[x] | j[x+1]) & P
            a, b = ((62, 63) if x == 2 else (60, 61))
            assert b in j[a] and not ({a, b} & old)
            assert all(I & {a, b} for I in top)
            # Singleton projections force both endpoints of an edge.
            for z in (a, b):
                I = next(I for I in top if I-old == {z})
                print(f"  shore {x}: forced {z} by", *sorted(I))
            assert all(I & old for I in near)
            for v in (x, x+1):
                assert independent(j, j[v] & P) and all(I & j[v] for I in top)

        R = set().union(*low)
        print("  relevant component orders", *map(len, components(j, R)))
        if sign == 0:
            continue
        assert R == P and len(list(components(j, R))) == 1
        h = 61
        pieces = list(components(j, R-{h}))
        assert list(map(len, pieces)) == [54, 1, 2]
        # Maxima certified by restrictions of two global tops and the base bound.
        for take in (False, True):
            I = next(I for I in top if (h in I) == take)
            assert [len(I & k) for k in pieces] == [21, 1-int(take), 1]
            print(f"  h={int(take)} top", *sorted(I))
        B, D = [pieces[0] & j[x] for x in (2, next(i for i in (4, 5) if i in j[2]))]
        assert B.isdisjoint(D) and all(I & B and I & D for I in top)
        # f=60 and its sole neighbour h. Swap which transversal is B if needed.
        if 14 in B:
            B, D = D, B
        assert 14 not in B
        q = min(B)
        rows = dict(zip(SITES, [
            D | {60}, B, {h}, B | {h}, set(), {60} | ((j[q] & R) - D), D]))
        assert all(independent(j, row) for row in rows.values())
        ranks = [top, near, low]

        def exact(t):
            return next((i for i, rank in enumerate(ranks)
                         if any(not (I & t) for I in rank)), 3)

        masks(rows, exact)
        for s in SITES:
            print(f"  {s}", *sorted(rows[s]))
        print(f"  sign {sign}: all {len(MASKS)} masks pass at cap 24")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    symbolic()
    fixture(sys.stdin.buffer.read())
