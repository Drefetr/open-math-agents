"""Verify Example.md. Python 3.10+, standard library, run with assertions."""
from itertools import combinations, product

bits, cols = range(2), range(4)
slots = tuple(product(bits, cols))
clauses = tuple((i, j, k) for i, j in slots for k in cols if max(j, k) >= 2)


def mate(j):
    return j ^ 1 if j < 2 else j


def local():
    # Matchings have one red and one blue endpoint. A missing matching
    # or clause guard costs one unit. It suffices to inspect loss <= 1.
    counts = [0, 0]
    for lost in range(-1, len(slots) + len(clauses)):
        for choices in product(bits, repeat=len(slots) - (0 <= lost < len(slots))):
            it = iter(choices)
            chosen = set()
            for a, (i, j) in enumerate(slots):
                if a == lost:
                    continue
                s = next(it)
                chosen.add((s, i ^ s, mate(j) if s else j))
            if any(a != lost and (0, i, j) in chosen and (1, i, k) in chosen
                   for a, (i, j, k) in enumerate(clauses, len(slots))):
                continue
            # In fact all selected points have one colour.
            assert len({s for s, _, _ in chosen}) == 1
            hits = {j for j in bits for s in bits
                    if all((s, i, j) in chosen for i in bits)}
            assert len(hits) >= 2 - int(lost >= 0)
            counts[int(lost >= 0)] += 1
    return counts


def host(extra, twins=1, bridge=False, test_r=0):
    nbr, signs = [], {}

    def new():
        nbr.append(set())
        return len(nbr)-1

    def edge(a, b, colour=-1):
        assert a != b and b not in nbr[a]
        nbr[a].add(b)
        nbr[b].add(a)
        signs[min(a, b), max(a, b)] = colour

    def colour(a, b):
        return signs[min(a, b), max(a, b)]

    v, p = new(), new()
    shores = [[new(), new()] for _ in bits]
    edge(v, p)
    for s in bits:
        for x in shores[s]:
            edge(v, x, s)
    for i, j in product(bits, repeat=2):
        edge(shores[0][i], shores[1][j], 1 ^ i ^ j)

    module = [set(), set()]
    data = []
    for d, (a, c) in enumerate((shores, shores[::-1])):
        h = {(s, i, j): new() for s in bits for i, j in slots}
        g = {t: new() for t in clauses}
        data.append((h, g))
        module[d] = set(h.values()) | set(g.values())
        for (s, i, j), x in h.items():
            edge(x, a[i], s)
            if j < 2:
                edge(x, c[j], i ^ j)
                if i == 0:
                    edge(x, h[s, 1, j], 1 - s)
            if s == 0:
                edge(x, h[1, 1-i, mate(j)])
        for (i, j, k), guard in g.items():
            r, l = h[0, i, j], h[1, i, k]
            edge(r, l, 0)
            edge(guard, a[1-i])
            edge(guard, r, 1)
            edge(guard, l, 0)

    bags = [{new() for _ in range(twins)} for _ in range(extra)]
    paths = [[], []]
    for i, j in combinations(range(extra), 2):
        # The nonempty samples are K2, the three-vertex path and C5.
        if j == i+1 or (extra == 5 and (i, j) == (0, 4)):
            for u, w in product(bags[i], bags[j]):
                edge(u, w)
            continue
        for d in bits:
            for _ in range(twins):
                x, y = new(), new()
                paths[d].append((x, y))
                module[d].update((x, y))
                edge(x, y)
                edge(shores[d][0], x)
                edge(shores[d][1], y)
                for u in bags[i]:
                    edge(u, x)
                for w in bags[j]:
                    edge(w, y)

    # Optional local models for Live.md. No claim these are signal senders
    # or noncolourable seeds. Include each possible profile on the link.
    auxiliary, deleted = set(), set()
    if test_r:
        assert extra in (3, 5) and 0 < test_r <= twins
        for left, right in product(*shores):
            point = new()
            auxiliary.add(point)
            for w in (left, right):
                edge(point, w, 1 - colour(left, right))
        for a in shores:
            for w in a:
                i, j = new(), new()
                auxiliary.update((i, j))
                edge(w, i, 0)
                edge(w, j, 1)
                edge(i, j, 0)
        for _ in bits:
            i, j, k = new(), new(), new()
            auxiliary.update((i, j, k))
            edge(i, j, 0)
            edge(i, k, 1)
            edge(j, k, 1)
            deleted.add(i)

    neutral = [set(), set()]
    ordinary = []
    target = {}
    m, repeat = max(5, 2*test_r), max(1, test_r)
    for d in bits:
        a = shores[d]
        for q in sorted(module[1-d] | auxiliary):
            for _ in range(repeat):
                x = new()
                neutral[d].add(x)
                target[x] = q
                edge(x, q)
                edge(x, next(w for w in a if w not in nbr[q]))
        ordinary.append([new() for _ in range(m)])
        for t, x in enumerate(ordinary[d]):
            neutral[d].add(x)
            edge(x, a[t % 2])
    pairs = [set(z) for z in zip(*ordinary)]
    for x, y in product(*neutral):
        if x in target and target[x] == target.get(y):
            continue
        if {x, y} not in pairs:
            edge(x, y)
    for x in ordinary[0][:test_r]:
        edge(p, x)

    extra_points = set()
    if bridge:
        assert extra == 2 and twins >= 2
        z0 = new()
        extra_points.add(z0)
        for x in pairs[0] | bags[1]:
            edge(z0, x)

    def finish(d, bag):
        return bag | {y if bag & nbr[x] else x for x, y in paths[d]}

    free = set().union(*bags)
    P = set(range(6, len(nbr)))
    assert P == set.union(*neutral, *module, free, extra_points, auxiliary)
    L = 40 + 2*len(paths[0])
    H = m + repeat*(L + len(auxiliary))
    assert len(nbr) == 6 + 2*L + extra*twins + len(auxiliary) + 2*H + bridge
    assert len(neutral[0]) == len(neutral[1]) == H
    P -= deleted
    b = len(neutral[0]) + 32 + len(paths[0]) + twins*bool(extra)
    triangles = 0
    for (x, y), s in signs.items():
        common = nbr[x] & nbr[y]
        assert bool(common) == (s != -1)
        for z in common:
            assert not (common & nbr[z])  # K4
            assert {s, colour(x, z), colour(y, z)} == {0, 1}
            triangles += int(y < z)
    assert nbr[v] == {p, *shores[0], *shores[1]}
    assert nbr[p] == {v} | set(ordinary[0][:test_r])
    projections = [0, 0, 0]
    for d, s in product(bits, repeat=2):
        def row(w):
            return {x for x in P & nbr[w] if colour(w, x) in (-1, s)}

        def ind(X):
            return all(not (row(x) & X) for x in X)

        def safe(X):
            for x in X:
                for y in X & nbr[x]:
                    assert colour(x, y) != -1 and not (X & nbr[x] & nbr[y])

        if test_r:
            assert min(len(row(i)) for i in P) >= test_r
            assert all(len(row(i)) >= test_r for i in range(1,6))
            for q in deleted:
                restored = {i for i, w in target.items() if w == q}
                assert len(restored) == 2*test_r and ind(restored)
        if paths[d] or bridge:
            seen = {min(P)}
            while True:
                more = set().union(*(row(x) for x in seen)) - seen
                if not more:
                    break
                seen |= more
            assert seen == P
        A, Ap = map(row, shores[d])
        h, g = data[d]
        full = neutral[d] | set(g.values()) | {h[s, i, j] for i, j in slots}
        assert full <= A | Ap
        for bag in bags or [set()]:
            top = full | finish(d, bag)
            assert top - (A | Ap) == bag
            assert ind(top) and len(top) == b
            safe(top | {v})
            for loss in range(min(3, len(bag))):
                for omit in combinations(bag, loss):
                    witness = top - set(omit)
                    assert ind(witness) and len(witness) == b - loss
                    assert witness - (A | Ap) == bag - set(omit)
                    projections[loss] += 1
            # Rank b-2 outside both anchors. Two points are lost, one
            # from each witness pair of the opposite module.
            h2, g2 = data[1-d]
            low = neutral[1-d] | set(g2.values()) | finish(1-d, bag) | {
                h2[s, i, j] for i, j in slots if j >= 2 or i ^ j != s}
            assert ind(low) and len(low) == b - 2 and not low & (A | Ap)
            assert all(low & z for z in pairs)
        def seven(rows):
            assert all(map(ind, rows))
            for x, y in [(0,1), (1,2), (0,4), (2,4), (1,6), (3,4), (4,5),
                         (5,6), (6,3)]:
                assert not rows[x] & rows[y]

        if bridge:
            # Exchange §3. X has exactly the second bag as its neighbourhood.
            X, M = bags
            assert set().union(*(row(x) for x in X)) == M
            T, = [row(w) for w in shores[1-d] if colour(w, shores[d][0]) == s]
            assert not A & T and not (A | Ap | T) & (X | M)
            i, j = sorted(M)[:2]
            seven([A, X, Ap, {i}, {j}, A | X, T])
            continue
        if extra in (2, 3):
            u, w = [set().union(*bags[k::2]) for k in bits]
            seven([A, u, Ap, pairs[0], w, pairs[1], pairs[2]])
        o = ordinary[d][0]
        assert o in A and not pairs[0] & ((A - {o}) | Ap)
        seven([A - {o}, pairs[0], Ap, pairs[1], pairs[0], pairs[2], pairs[3]])
    if test_r:
        print('Colourable control, r, dummy deletions, added vertices before neutrals',
              test_r, len(deleted), len(auxiliary))
    print(f'N={len(nbr)-len(deleted)} C={b+1} edges={len(signs)} triangles={triangles}'
          f' anchor choices=4 tops={4*max(1, extra)} lower={4*max(1, extra)} projections={projections}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print('local survivors at losses 0,1:', *local())
    for extra, twins in [(0, 1), (2, 1), (3, 1), (5, 1), (5, 2), (5, 3)]:
        host(extra, twins)
    host(2, 2, bridge=True)
