"""Small independent controls for the graph, row masks and matching proof."""
from itertools import combinations, product


def field():
    # Coordinates in GF(32), with modulus X^5 + X^2 + 1.
    q = 32
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= 37
            y >>= 1
        return z

    steps = {t*q + mul(t, mul(t, t)) for t in range(1, q)}
    assert all((i ^ j) not in steps for i in steps for j in steps)
    assert all((i ^ j) >= q for i, j in combinations(steps, 2))
    assert all(len({mul(t, x) for x in range(q)}) == q for t in range(1, q))
    rho = max(abs(sum((-1)**((c & t).bit_count()) for t in steps)) for c in range(1, q*q))
    assert rho*rho <= 9*q
    print('field', q, 'degree', len(steps), 'nonconstant spectral radius', rho)
    q = 2**96
    w = q*q
    n, d, f = 54000*w, 54*w, 13500*w
    e = (n+10**7-1)//10**7
    assert (q-1)**2 > 9*q*10**18 and (e-605)*1000 > w
    assert 16*e+8*d+80+8+4*1711+60 < n//100
    assert n+(n-f-d+11)+2*(d+6)+n//100 < 2*n+33+1711-5
    for size, bound in [(53996, n//100), (12000, n//100), (54, e)]:
        assert size*w >= 20*bound and size*q >= 144*10**7
    print('separation inequalities at exponent 96 OK')


def cube():
    for k in range(1, 7):
        full = (1 << k)-1
        traces = list(product((1, 2), repeat=k))
        rows = list(product((0, 1, 2), repeat=k))
        missed = {r: {i for i, t in enumerate(traces) if not any(
            a == b for a, b in zip(t, r))} for r in rows}
        assert all(missed.values())
        complementary = set()
        # All disjoint pairs of independent rows. 0 means absent.
        codes = ((0, 0), (1, 0), (0, 1), (2, 0), (0, 2), (1, 2), (2, 1))
        for choice in product(codes, repeat=k):
            r, s = zip(*choice)
            assert any((i ^ full) in missed[s] for i in missed[r])
            if len(missed[r]) == len(missed[s]) == 1:
                complementary.add((next(iter(missed[r])), next(iter(missed[s]))))
        assert complementary == {(i, i ^ full) for i in range(1 << k)}
        print('pairs', k, 'rows', len(rows), 'disjoint assignments', 7**k,
              'isolated ordered misses', len(complementary))


def masks(spec):
    edges = [tuple(map(int, e)) for e in spec.split()]
    assert len(set(edges)) == len(edges)
    assert all(a < b < 7 for a, b in edges)
    assert not any(all(pair in edges for pair in combinations(t, 2))
                   for t in combinations(range(7), 3))
    ranks = {k: [t for t in combinations(range(7), k)
                 if not any(pair in edges for pair in combinations(t, 2))]
             for k in range(2, 5)}
    assert ranks[3] and not ranks[4]
    return ranks


def repairs():
    cat = [
        '01 02 13 24 34 56',
        '01 02 03 14 25 36 45',
        '01 02 13 24 35 46 56',
        '01 02 03 14 15 24 26 56',
        '01 02 03 14 15 24 36 56',
        '01 02 03 14 25 36 45 46',
        '01 02 03 14 15 24 25 36 46',
        '01 02 03 14 15 24 26 35 56',
        '01 02 03 14 15 24 25 34 36 56',
    ]
    seven = '03 04 13 14 23 24 05 16 56'
    four = seven.replace('23 ', '')
    M, D, C = masks(seven), masks(four), masks(cat[5])
    assert set(D[3])-set(M[3]) == {(2, 3, 5), (2, 3, 6)}
    p = [4, 0, 1, 2, 3, 5, 6]
    assert {tuple(sorted(p[int(j)] for j in e)) for e in cat[3].split()} == {
        tuple(map(int, e)) for e in four.split()}
    # Check minimum guaranteed hits for each trace kind against every mask.
    def pay(graph, rank, hits):
        assert all(any(hits[i] for i in mask) for mask in graph[rank])
    for spec in cat:
        for rank in (2, 3):
            pay(masks(spec), rank, [1]*7)
    for side in (0, 1):
        for graph in (M, D):
            pay(graph, 2, (1, 1, 1, 1, 0, 1, 1))
        pay(M, 2, (1, 1, 1, side, 1-side, 1, 1))
        pay(C, 2, (side, 0, 1, 1, 1-side, 1, 1))
    count = 0
    for a, ap, d, dp in product(range(2), repeat=4):
        if not (a or ap) or not (d or dp):
            continue
        # E hits both mixed-near lists. The trimmed anchor hits equal the originals.
        contact = not (a or d) or not (ap or dp)
        pay(C, 3, (0, contact, a, ap, 0, dp, d))
        pay(M, 3, (a, a, ap, 0, 0, 1, 1))
        for at_i, w, left, right in product(range(2), repeat=4):
            other = not at_i
            pay(M, 3, (a, a, ap, at_i and w, at_i and not w, other, other))
            pay(D, 3, (a, a, ap, other or left or right, 0,
                       other or not left, other or not right))
            count += 1
    print('independent pairs/triples', [(len(T[2]), len(T[3])) for T in (M, D, C)])
    print('near patterns', count, 'unrestricted types', len(cat), 'OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    field()
    cube()
    repairs()
