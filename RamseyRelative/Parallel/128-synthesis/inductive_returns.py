"""Local checks for InductiveReturns.md. Run with assertions enabled."""
from itertools import combinations
from boundary_gain import subsets, points, rank_function
from joint_precolouring import bits, base, edge, neighbours, projection
from signed_returns import bans


def feasible(n, graph):
    """Return all pinnable subsets of triangle edges by two independent tests."""
    es = sorted(graph)
    full = (1 << len(es))-1
    triangles = [sum(1 << j for j, e in enumerate(es) if e & t == e)
                 for t in map(sum, combinations(list(points((1 << n)-1)), 3))]
    triangles = [t for t in triangles if t.bit_count() == 3]
    active = 0
    for t in triangles:
        active |= t
    subgraphs, signs = set(), set()
    for keep in subsets(active):
        bare = keep
        for t in triangles:
            if t & keep == t:
                bare &= ~t
        if all(t & keep == t or t & bare for t in triangles):
            subgraphs.update(subsets(bare))
    for negative in subsets(active):
        for positive in subsets(active ^ negative):
            if all(bool(t & negative) == bool(t & positive) for t in triangles):
                signs.update(subsets(negative))
                break
    assert signs == subgraphs
    return es, triangles, active, signs


def small():
    edges = list(map(sum, combinations(list(points(31)), 2)))
    count = cases = failed = 0
    for mask in range(1 << len(edges)):
        g = {e for j, e in enumerate(edges) if mask >> j & 1}
        if any(sum(e & t == e for e in g) == 6 for t in map(sum, combinations(points(31), 4))):
            continue
        es, triangles, active, ok = feasible(5, g)
        count += 1
        for pins in subsets(active):
            cases += 1
            if pins in ok:
                continue
            failed += 1
            for side in subsets(31):
                cross = sum(1 << j for j, e in enumerate(es) if (side & e).bit_count() == 1)
                if not all((t & cross).bit_count() == 2 for t in triangles):
                    continue
                assert pins & ~cross
                assert any((t & pins & cross).bit_count() == 2 for t in triangles)
    print("graphs, pin sets, failures", count, cases, failed)


octa = {bits(i, j) for i, j in combinations(range(6), 2) if i//2 != j//2}
pins = {bits(i, j) for i, j in ((0, 2), (0, 4), (1, 3), (1, 5), (2, 5), (3, 4))}


def host(k):
    # Each vertex has its own leaf and two bridge vertices.
    g = set(base)
    s, t = 2899, 2772
    w = contacts = available = 0
    g.update(e << 12 for e in octa)
    for i in range(6):
        v, leaf, a, d, z = 12+i, 18+i, 24+i, 30+i, 36+i
        col, partner = (v, leaf) if i < 4 else (leaf, v)
        g.update(bits(j, l) for j, l in ((7,a), (a,d), (d,col), (col,partner), (leaf,z)))
        w |= bits(v, leaf)
        s |= bits(a, col)
        t |= bits(d, partner)
        contacts |= bits(z)
        available |= bits(v)
    start = 42
    for pair in sorted(pins):
        for _ in range(k):
            g.update(x | (1 << start) for x in points(pair << 12))
            contacts |= 1 << start
            start += 1
    common = bits(*range(start, start+6*k+2))
    s |= common
    t |= common
    g.update(x | y for x in points(contacts) for y in points(common))
    all_v = (1 << (start+6*k+2))-1
    assert not t & neighbours(1,g) & neighbours(2,g)
    assert not any(f & t == f for f in bans(all_v ^ edge, g))
    assert not any(f & s == f for f in bans(all_v, g - {edge}))
    original = bans(all_v, g)
    assert all(not any(e & tips == e for e in g)
               for p in g for i,j in [tuple(points(p))]
               for tips in [neighbours(i,g) & neighbours(j,g)])
    options = projection(original, s & t, t & ~s, s & ~(t | edge | bits(8)))
    assert all(any(row == (bits(i, i+6),) for row in options) for i in range(12, 18))
    r = contacts | (s & 4095 & ~1) | bits(*range(24,30))
    assert t.bit_count() == 20 + 6*k and r.bit_count() == t.bit_count()-2
    assert not any(f & r == f for f in bans(all_v ^ w,g))
    residual = {f & w for f in original if f & (r | w) == f}
    assert sum(f for f in residual if f.bit_count() == 1) == w ^ available
    assert {p >> 12 for p in residual if p.bit_count() == 2 and p & available == p} == pins
    assert rank_function(residual)(w) == 2
    print("multiplicity, order, rank", k, all_v.bit_count(), t.bit_count())


if __name__ == "__main__":
    small()
    es, triangles, _, ok = feasible(6, octa)
    mask = sum(1 << j for j, e in enumerate(es) if e in pins)
    assert mask not in ok and not any(t & mask == t for t in triangles)
    for k in (1, 2, 4):
        host(k)
