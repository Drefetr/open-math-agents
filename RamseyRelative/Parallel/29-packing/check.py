"""Replay the local witnesses directly from the two prescribed graphs."""
from itertools import chain, combinations, product
from cell import BARE, LINKS, Q, SHORES, SIGNS, Cell


def check_edges(g):
    counts = [0, 0, 0]
    triangles = 0
    for x, row in enumerate(g):
        for y, s in row.items():
            if y < x:
                continue
            assert x < y and g[y][x] == s
            common = row.keys() & g[y].keys()
            assert bool(common) == (s != BARE)
            counts[s+1] += 1
            for z in common:
                assert {s, row[z], g[y][z]} == {0, 1}
                assert common.isdisjoint(g[z])
                triangles += y < z
    assert set(g[0]) == {1, *LINKS} and g[0][1] == BARE
    for i, j in product(*SHORES):
        assert g[0][i] != g[0][j] and g[i][j] == 1 ^ (i & 1) ^ (j & 1)
    assert all(set(g[u]).intersection(Q) == {u-1, u+1}.intersection(Q)
               for u in Q)
    print('  bare, signs 0/1, triangles', *counts, triangles)


def free(g, row, s):
    return all(t == 1-s or y not in row for x in row for y, t in g[x].items())


def core_check(c):
    # Enumerate every choice losing at most one guard or one bare pair.
    g = c.g
    for shore, other in (SHORES, SHORES[::-1]):
        pairs, guards = c.coredata[shore]
        assert len(pairs) == 8 and len(guards) == 24
        assert all(g[x][y] == BARE for x, y in pairs)
        tally = [0, 0]
        for lost in range(-1, 32):
            for state in product(SIGNS, repeat=8):
                if 0 <= lost < 8 and state[lost]:
                    continue
                U = {pair[b] for t, (pair, b) in enumerate(zip(pairs, state)) if t != lost}
                U.update(z for t, z in enumerate(guards, 8) if t != lost)
                if any(y in g[x] and (g[x][y] == BARE or U & g[x].keys() & g[y].keys())
                       for x, y in combinations(U, 2)):
                    continue
                blocked = sum(any(y in g[x] for x, y in combinations(U & g[i].keys(), 2))
                              for i in other)
                assert blocked >= len(U)-30
                tally[32-len(U)] += 1
        print('  core', shore, 'safe 32,31', *tally)


def signed_rows(g, s):
    return {i: {z for z, t in g[i].items() if z >= 6 and t != 1-s} for i in range(1, 6)}


def projections(c, s, L):
    g = c.g
    for a, b in SHORES:
        base = set(c.F[a]) | set(c.F[b])
        if not c.special:
            assert free(g, base, s) and base <= L[a] | L[b]
            continue
        pairs, guards = c.coredata[a, b]
        base.update(t[s] for t in pairs)
        base.update(guards)
        assert len(base) == 108032 and free(g, base, s) and base <= L[a] | L[b]
        # Check independence of the varying part and all edges back to the base.
        assert len(c.slots[a, b]) == 1711
        for u in Q:
            rest = {u} | {x if u not in g[x] else y for x, y in c.slots[a, b]}
            assert len(rest) == 1712 and rest - (L[a] | L[b]) == {u}
            for x in rest:
                assert all(t == 1-s or (y not in rest and y not in base)
                           for y, t in g[x].items())


def matching(c, s, L):
    g = c.g
    for i in LINKS:
        A, companion = L[i], L[i ^ 1]
        assert len(A) == 54000+13500+54 + (20+1711)*c.special
        assert free(g, A, s) and not (A & companion)
        pairs = list(c.pairs(i, s))
        if c.special:
            pairs.append(c.W[i])
        U = set(chain.from_iterable(pairs))
        assert len(U) == 2*len(pairs) and U.isdisjoint(A | companion)
        assert len(A)+len(pairs) == 108000+(32+1711)*c.special
        for x, y in pairs:
            for a, b in ((x, y), (y, x)):
                assert {z for z, t in g[a].items() if t != 1-s
                        and (z in A or z in U)} == {b}
                left, right = sorted(g[a].keys() & set(Q))
                assert right-left == 3
                cycle = [a, left, left+1, right-1, right, a]
                assert all(g[v][u] == BARE for v, u in zip(cycle, cycle[1:]))
        print('  sign', s, 'link', i, 'row, pairs', len(A), len(pairs))


def payment(c, s):
    # Recover all helper users, penalties and guarded groups from adjacency.
    g = c.g
    for i in LINKS:
        opposite = {z for z, t in g[i].items() if z >= 66 and t == 1-s}
        helpers = set(c.D[i, s])
        targets = {z: {v for v in helpers if g[z].get(v) == s} for z in opposite}
        assert len(targets) == 54+6*c.special
        assert all(len(a) == 4 for a in targets.values())
        assert all(sum(y in a for a in targets.values()) <= 5 for y in helpers)
        debts = {tuple(sorted((z, w))) for z, w in combinations(opposite, 2)
                 if targets[z] & targets[w]}
        used = set()
        for x, y in c.pairs(i, s):
            nx = {v for v in g[x] if v != y and v not in Q}
            ny = {v for v in g[y] if v != x and v not in Q}
            if g[x][y] == BARE:
                if nx or ny:
                    assert len(nx) == len(ny) == 1
                    assert all(g[t][u] == BARE for t, ns in ((x, nx), (y, ny)) for u in ns)
                    debts.remove(tuple(sorted(nx | ny)))
                continue
            assert g[x][y] == s
            common = nx & ny
            z, = common & opposite
            guards = common - {z}
            assert len(guards) == 2 and guards.isdisjoint(used)
            assert all(t in c.S[i] and set(g[t]) == {i, x, y} for t in guards)
            used.update(guards)
            assert len(nx - ny) == len(ny - nx) == 1
            assert all(g[t][u] == 1-s for t, ns in ((x, nx), (y, ny)) for u in ns)
            for h in nx ^ ny:
                targets[z].remove(h)
        assert not debts and not any(targets.values())
        assert all(set(g[t]) == {i} for t in c.S[i][-12000:])
        if c.special:
            assert all(sum(t in c.S[i] for t in g[u]) == 10 for u in Q)
            assert len(g[1].keys() & set(c.S[i])) == 1


def legal_repairs(c, s, L):
    """Test the displayed rows on the exceptional cell and shared labels."""
    g = c.g
    seven = '03 04 13 14 23 24 05 16 56'
    six = '01 02 03 14 25 36 45 46'
    even, odd = set(Q[::2]), set(Q[1::2])
    assert free(g, even, s) and free(g, odd, s)
    assert all((even | odd).isdisjoint(row) for row in L.values())

    def test(spec, rows):
        # All original rows, subsets and both path colours already independent.
        assert all(free(g, row, s) for row in rows if len(row) < 30)
        for a, b in spec.split():
            assert rows[int(a)].isdisjoint(rows[int(b)])

    def pool(offset, omit=None):
        return {c.F[j][u] for j in LINKS if j != omit for u in (offset, offset+1)}

    unrestricted = [pool(2*k) for k in range(7)]
    assert all(free(g, r, s) for r in unrestricted)
    assert all(x.isdisjoint(y) for x, y in combinations(unrestricted, 2))
    for i in LINKS:
        j = i ^ 1
        A, Ap = L[i], L[j]
        d, = [v for v in LINKS if v not in (i, j) and g[i][v] == 1-s]
        test(six, (even, L[1], A, Ap, odd, L[d ^ 1], L[d]))
        R, S = pool(0, i), pool(2, i)
        z0, z1 = c.W[i]
        t, h = c.F[j][4], c.F[d][4]
        test(seven, (A, A, Ap-{t}, {t, h, z0}, {z1}, R, S))
        f1, f2 = c.F[i][:2]
        test(seven, (A-{f1}, A-{f2}, Ap, even, odd, R | {f1}, S | {f2}))
        (a, b), (u, v) = c.plain[i, s]
        test(seven.replace('23 ', ''), (A, A, Ap, pool(4, i) | {a, u},
                                        set(), R | {b}, S | {v}))
        assert all(set(g[x]) == {k} for k in LINKS for x in c.F[k][:4])


def run(special):
    c = Cell(special)
    print('special' if special else 'ordinary', 'positions', len(c.g)-66, flush=True)
    assert len(c.g)-66 == (924676 if special else 917568)
    check_edges(c.g)
    if special:
        core_check(c)
    for s in SIGNS:
        L = signed_rows(c.g, s)
        projections(c, s, L)
        matching(c, s, L)
        payment(c, s)
        if special:
            legal_repairs(c, s, L)
    print('  structure, payments and projections OK', flush=True)
    if special:
        print('  repair triangle checks on all eight orders OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    run(False)
    run(True)
