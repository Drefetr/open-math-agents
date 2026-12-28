"""A direct extension by seven sites even when no three-site core fits."""
from itertools import product, combinations, combinations_with_replacement
from pivot import EDGES, independent, profile, output, graph, simple_tf, vertices, pivot


def labels(s):
    return ''.join(str(i) for i in vertices(s))


def mask(s):
    return sum(1 << int(c) for c in s)


def counts():
    d = graph(7, EDGES)
    assert simple_tf(d)
    sets = profile(d)[1]
    tests = [''.join('xyzuvwt'[i] for i in vertices(s))
             for s in sets if s.bit_count() >= 2]
    assert set(tests) == set('xz xu xw xt yu yv yw zu zw zt uw vt xzu xzw xzt xuw yuw zuw xzuw'.split())
    print('Independent site sets needing rank tests', len(tests))


def direct(j, rows, b):
    rank, _ = profile(j)
    full = (1 << len(j))-1
    assert all(independent(j, s) for s in rows)
    assert all(not rows[i] & rows[k] for i, k in EDGES)
    x, y, z, u, v, w, t = rows
    k = u | w
    for s in [x, z, k, y | u, y | w, y | v, v | t]:
        assert rank[full & ~s] <= b-1
    for s in [x | z, k | x, k | z, k | y]:
        assert rank[full & ~s] <= b-2
    assert rank[full & ~(k | x | z)] <= b-3
    output(j, rows, b)


def no_three():
    j = graph(9, [(0,3),(0,4),(0,5),(0,8),(1,3),(1,7),(2,3),(2,4),
                  (2,8),(3,6),(5,6),(5,7),(6,8),(7,8)])
    rank, sets = profile(j)
    b, full = rank[-1], 511
    assert b == 4 and simple_tf(j)
    rows = [s for s in sets if rank[full ^ s] < b]
    assert list(map(labels, rows)) == ['25','125','46','146','467']
    a, r, c, z, e = map(mask, ['25','46','125','146','37'])
    assert all(s in rows for s in (a, r, c, z)) and independent(j, e)
    assert not a & z and not r & c
    assert all(rank[full & ~(s | t)] == b-2 for s, t in ((a, r), (c, z)))
    for s, t in ((a, c), (r, z)):
        assert rank[full & ~(s | t)] == b-1
        assert rank[full & ~(s | t | e)] <= b-2
    # For any two sites their rows must be disjoint or cover all near sets.
    def compatible(x, y):
        return not x & y or rank[full & ~(x | y)] <= b-2
    assert not any(all(compatible(x, y) for x, y in combinations(triple, 2))
                   for triple in combinations_with_replacement(rows, 3))
    direct(j, tuple(map(mask, ['25','0','46','14','8','347','2'])), b)
    print('Order, cap, top rows, compatible triples, output order, cap',
          len(j), b, len(rows), 0, len(j)+7, b+1)


def failed_middle():
    # Same exterior as Middle §4. Both pivots work.
    j = graph(8, [(0,1),(0,4),(0,5),(1,2),(1,6),(2,5),(3,6),(3,7),
                  (4,6),(4,7),(5,6),(5,7)])
    a, r, l = map(mask, ['03','24','17'])
    for q in vertices(l):
        pivot(j, 4, a, r, l, q, r)
    print('Pivots on the failed-middle example', 2)



def signed():
    # Reuse the compressed safety and trace checks on the signed hosts.
    import sys
    from contextlib import redirect_stdout
    from io import StringIO
    from pathlib import Path
    from pivot import attach, edge
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'Shared'))
    from completion import demand_case
    from opposite import verify, link
    for near in (False, True):
        for name, fn, args in [('demand', demand_case, (near, False)),
                               ('shielded', demand_case, (near, True)),
                               ('pentagon', verify, (near, False)),
                               ('open', verify, (near, True)),
                               ('six', verify, (near, False, True))]:
            with redirect_stdout(StringIO()):
                host, sides = fn(*args)
            n = len(host)-6
            full = (1 << n)-1
            count = 0
            for i, j in link:
                sign = int(bool(sides[0][i] >> j & 1))
                H, G = sides[sign], sides[1-sign]
                J = [s >> 6 for s in H[6:]]
                for a, c in ((i, j), (j, i)):
                    X, Z, D, T = (H[k] >> 6 for k in (a, a ^ 1, c, c ^ 1))
                    centre = X & D
                    if centre.bit_count() != 1 or D & T:
                        continue
                    h, = vertices(centre)
                    Y = D ^ centre
                    V = (G[c] & G[h+6]) >> 6
                    if V & Z:
                        continue
                    assert V and not (V | Y) & (X | Z)
                    assert independent(J, V)
                    for q in vertices(full & ~(X | Z)):
                        N = J[q]
                        if (N | (1 << q)) & (T | V | centre | J[h]):
                            continue
                        U, W = (X & ~N) | (1 << q), N | centre
                        out = attach(J, X, Y, Z, U, V, W, T)
                        for r, s in EDGES:
                            edge(out, n+r, n+s)
                        assert simple_tf(out) and len(out) == n+7
                        assert all(out[k] & full == J[k] for k in range(n))
                        count += 1
                        break
            assert count
            print('Single-centre outputs, variant, near, order, directions', name, near, n+6, count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts()
    failed_middle()
    no_three()
    signed()
