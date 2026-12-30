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


def example(m, locked=False):
    g, A, B, H0, Q, blocks, su, sx = guard.build(21, True)
    if locked:
        # Force both L-block shores out of all A- and Q-sites.
        for part, q in zip(blocks[2][:2], list(members(Q))[2:]):
            for z in members(part):
                edge(g, z, next(members(A)))
                edge(g, z, q)
        print('modified host')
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
    if locked:
        verify(g, out, D, sites, A, B, H, Q)
    if m in (5, 308, 309):
        input_cap = guard.cap(g)
        assert input_cap == 51+m
        print('input cap', input_cap)
        alternatives(g, D, sites, (A, B, H, Q), blocks, P, m, locked)


def alternatives(g, D, sites, classes, blocks, P, m, locked):
    V = (1 << len(g))-1
    L = mask(11, 12, 13, 14)
    assert L == (g[4] & g[5]) & ~mask(6)
    c, d, _ = blocks[0]
    C, E, _ = blocks[2]
    assert independent(g, C) and independent(g, E)
    assert not (C | E) & sum(classes)
    if locked:
        check_lower_bound(g, D, classes, C, E, L)
    base = output(g, D, [*classes, 0], GUARD)
    intrinsic = audit(g, D)
    before = audit(g, V)
    plans = [('split', [(6, c), (0, d | P), (3, C), (1, E)])]
    if not locked:
        plans.append(('tips', [(6, E), (0, C), (3, C)]))
    for name, additions in plans:
        out = base.copy()
        for i, row in additions:
            for z in members(row):
                edge(out, sites[i], z)
        after = audit(out, V)
        assert after == intrinsic + (m if name == 'split' else 0)
        assert before-after == (308 if name == 'split' else 308+m)
        returns = {I: L if name == 'tips' or not I & 1 else mask(6, 0, 2, 4)
                   for I in EXCEPTIONAL}
        verify(g, out, D, sites, *classes, returns=returns)
        if name == 'split':
            # Certificates that neither of these two quartets works throughout.
            for I, pair, wrong in [(mask(0, 6, 7, 14), (C & -C) | (E & -E), L),
                                   (mask(1, 3, 6, 12), mask(101, 102), mask(6, 0, 2, 4))]:
                assert safe(out, V, pair | mask(*(sites[i] for i in members(I))))
                assert not safe(g, V, pair | wrong)
        cap = guard.cap(out)
        assert cap == 51+m
        print(name, 'm', m, 'marks', after, 'saving', before-after, 'cap', cap)


EXCEPTIONAL = {mask(0, 3, 6, 12), mask(0, 6, 7, 14), mask(0, 6, 12, 14), mask(1, 3, 6, 12)}


def check_lower_bound(g, D, classes, C, E, L):
    """Local premises forcing the hub on 0,6,12,14 in the modified family."""
    A, B, H, Q = classes
    F, groups, _ = GUARD
    Y = mask(7, 8, 9, 10)
    assert D | Y | L | mask(*range(7)) == (1 << len(g))-1
    assert all(F[i] & groups[1] and F[i] & groups[2] for i in (0, 6, 12, 14))
    assert all(any(g[y] >> b & 1 and not g[y] & g[b] for b in members(B))
               for y in members(Y))
    assert all(g[z] & A and g[z] & Q for z in members(C | E))
    assert all(g[z] & E == E for z in members(C))
    for t in members(L):
        for z in members(C | E):
            assert g[t] >> z & 1
            assert any(g[b] & g[z] & D for b in members(B & g[t] & g[z]))
    assert H & mask(15) and g[1] & mask(15) and not g[1] & g[15]
    assert g[0] & mask(5) and g[0] & g[5] & B
    assert g[3] & mask(4) and g[3] & g[4] & H
    assert F[0] & mask(1)


def verify(g, out, D, sites, A, B, H, Q, returns=None):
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
    # A marked old pair is ambient. After testing singletons the only
    # possible new failure on that pair is a triangle with a return label.
    marked = [0]*len(g)
    for z, t in combinations(members(D), 2):
        if out[z] >> t & 1 and out[z] & out[t]:
            assert g[z] & g[t]
            edge(marked, z, t)
    bare = {s: sum(mask(z) for z in members(out[s] & D) if not out[s] & out[z])
            for s in sites}
    forbidden = {}
    exceptional = set()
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
            exceptional.add(I)
            roots = returns[I] if returns is not None else mask(6, 0, 2, 4)
        assert roots.bit_count() >= I.bit_count() and safe(g, V, roots)
        assert not roots & D
        rows = [sites[j] for j in members(I)]
        allowed = D
        for s in rows:
            allowed &= ~bare[s]
        if roots not in forbidden:
            forbidden[roots] = sum(mask(z) for z in members(D)
                                   if not safe(g, V, roots | mask(z)))
        assert not forbidden[roots] & allowed
        for r in members(roots):
            link = g[r] & allowed
            for z in members(link):
                conflicts = marked[z] & link
                if conflicts:
                    for s in rows:
                        if out[s] >> z & 1:
                            conflicts &= ~out[s]
                    assert not conflicts
    assert exceptional == EXCEPTIONAL and count == 366
    if returns is None and len(g) == 106:
        print('independent masks', count, 'exceptional', len(exceptional))


if __name__ == '__main__':
    guard.run(21, True)
    example(5)
    example(307)
    example(308)
    example(309)
    example(308, locked=True)
