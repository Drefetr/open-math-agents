"""Python 3.10+. Run with -B, assertions enabled."""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'JointRepair'))
import guard
from bare import GUARD
from check import edge, independent, members, safe, subsets
from mixed import output, price
from witnesses import audit, mask

if not __debug__:
    raise RuntimeError("Assertions required")


def example(m):
    g, A, B, H0, Q, blocks, su, sx = guard.build(21, True)
    n = len(g)
    cycle = list(range(n, n+m))
    g.extend([0]*m)
    for i, z in enumerate(cycle):
        if i < 5:
            edge(g, z, cycle[(i-1) % 5])
        else:
            edge(g, z, cycle[1])
            edge(g, z, cycle[4])
        for r in (6, next(members(A)), next(members(Q))):
            edge(g, z, r)
    V = (1 << len(g))-1
    before = audit(g, V)
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    D = V & ~(j | k)
    R = D & ~i
    assert [s.bit_count() for s in (i, j, k, V ^ D, V ^ R)] == [10, 9, 9, 15, 20]
    H = H0 | mask(15)
    assert H == D & g[3] & g[4] and not g[1] & g[15]
    assert Q == D & g[0] & g[1] and not Q & H and Q.bit_count() == 4
    assert A == R & g[1] & g[2] and B == R & g[0] & g[5]
    c, d, _ = blocks[0]
    P = mask(*cycle)
    assert g[6] & D == c | d | P
    assert g[6] & D & (g[0] | g[2] | g[4]) == c | d
    for z in cycle:
        assert g[z] & A and g[z] & Q
    sites = list(members(V ^ D))
    out = output(g, D, [A, B, H, Q, 0], GUARD)
    for s, row in [(6, c), (0, d | P), (3, d | P)]:
        for z in members(row):
            edge(out, sites[s], z)
    after = audit(out, V)
    assert after == audit(g, D)+2*m and before-after == 308-m
    print('cycle order', len(g), 'marks', before, 'intrinsic', audit(g, D), 'output', after)
    if m == 5:
        print('cycle caps', guard.cap(g), guard.cap(out))
        verify(g, out, D, sites, A, B, H, Q)


def verify(g, out, D, sites, A, B, H, Q):
    F, groups, _ = GUARD
    V = (1 << len(g))-1
    assert all(independent(F, row) for row in F)
    assert all(out[z] & D == g[z] & D for z in members(D))
    for i, s in enumerate(sites):
        assert out[s] & ~D == mask(*(sites[j] for j in members(F[i])))
        assert all(not out[s] & out[t] for t in members(out[s] & ~D))
        for group, cls in zip(groups, [A, B, H, Q]):
            if group >> i & 1:
                assert cls & out[s] == cls
                assert all(not out[s] & out[z] for z in members(cls))
    pairs = [(z, t) for z, t in combinations(members(D), 2)
             if out[z] >> t & 1 and out[z] & out[t]]
    assert all(g[z] & g[t] for z, t in pairs)
    exceptional = []
    count = 0
    for I in subsets(32767):
        if not independent(F, I):
            continue
        count += 1
        useA, useB, useH, useQ = [bool(I & group) for group in groups[:4]]
        roots = mask(2, 3, 5)
        if useH:
            roots |= mask(4)
            if useQ:
                if useA:
                    roots |= mask(1)
                if useB:
                    roots |= mask(0)
        elif useQ and useB:
            roots |= mask(0)
        elif I.bit_count() > 3:
            exceptional.append(tuple(members(I)))
            roots = mask(6, 0, 2, 4)
        assert roots.bit_count() >= I.bit_count() and safe(g, V, roots)
        rows = [sites[j] for j in members(I)]
        allowed = D
        for s in rows:
            for z in members(out[s] & D):
                if not out[s] & out[z]:
                    allowed &= ~mask(z)
        for z in members(allowed):
            assert safe(g, V, roots | mask(z))
        for z, t in pairs:
            pair = mask(z, t)
            if not pair & ~allowed and not any(out[s] & pair == pair for s in rows):
                assert safe(g, V, roots | pair)
    assert sorted(exceptional) == [(0, 3, 6, 12), (0, 6, 7, 14),
                                   (0, 6, 12, 14), (1, 3, 6, 12)]
    print('independent masks', count, 'exceptional', len(exceptional))


if __name__ == '__main__':
    guard.run(21, True)
    example(5)
    example(307)
    example(308)
