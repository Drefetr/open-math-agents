"""Exact bitmask test and finite controls. Run Python 3.10+ without -O."""
from itertools import combinations, permutations, product
from functools import reduce
from operator import or_

SITES = 'xyzuvwt'
OLD = 'xy yz xv zv yt uv vw wt tu'.split()
NEW = [e for e in OLD if e != 'xv']


def site_sets(edges):
    return [''.join(t) for k in range(2, 8) for t in combinations(SITES, k)
            if not any(a in t and b in t for a, b in edges)]


SETS = site_sets(NEW)


def graph(n, edges, C):
    N = [0]*n
    for a, b in edges:
        assert 0 <= a < b < n
        N[a] |= 1 << b
        N[b] |= 1 << a
    ind = [0]
    for a in range(n):
        ind += [x | 1 << a for x in ind if not x & N[a]]
    assert all(x in ind for x in N)
    assert C >= 4 and max(map(int.bit_count, ind)) < C
    ranks = {k: [x for x in ind if x.bit_count() == C+1-k] for k in (2, 3, 4)}
    return ind, ranks


def hits(row, family):
    return all(row & x for x in family)


def prefixes(ind, ranks, a, z):
    """Yield (Y,T,U,W,forbidden,demands) after all tests avoiding v."""
    top, near, low = (ranks[k] for k in (2, 3, 4))
    lower = [l for l in low if not l & (a | z)]
    for y in ind:
        if y & (a | z):
            continue
        active = [i for i in top if not i & y]
        joint = [i for i in near if not (i & a and i & z and i & y)]
        candidates = [r for r in ind if hits(r, active)]
        for u, w in product(candidates, repeat=2):
            k = u | w
            if not hits(k, top) or not hits(k, joint) or not hits(k, lower):
                continue
            for t in ind:
                if t & (y | k):
                    continue
                off = z | k
                demands = [q & ~off for q in top if not (q & y and q & t)]
                demands += [q & ~off for q in near if not q & (a | t)]
                yield y, t, u, w, off, demands


def solve(n, edges, C, a, z):
    """Exterior vertices 0..n-1, edges i<j, anchors bitmasks. Return rows or None."""
    ind, ranks = graph(n, edges, C)
    assert a in ind and z in ind
    assert hits(a, ranks[2]) and hits(z, ranks[2]) and hits(a | z, ranks[3])
    for y, t, u, w, off, demands in prefixes(ind, ranks, a, z):
        for v in ind:
            if not v & off and hits(v, demands):
                return dict(x=a, z=z, y=y, t=t, u=u, w=w, v=v)
    return None


def sites():
    assert set(SETS)-set(site_sets(OLD)) == {'xv', 'xvt'}
    assert max(map(len, SETS)) == 4
    print('new sets', *[t for t in SETS if 'v' in t and 'x' in t])
    print('site counts', [sum(len(t) == r for t in SETS) for r in (2, 3, 4)])
    print('degree bounds C minus', [sum(s in e for e in NEW) for s in SITES])
    g = {frozenset(e) for e in OLD}
    aut = []
    for p in permutations(SITES):
        m = dict(zip(SITES, p))
        if {frozenset((m[x], m[y])) for x, y in OLD} == g:
            aut.append(m)
    sub = [a for a in aut if {a['x'], a['z']} == {'x', 'z'}]
    print('automorphisms', len(aut), 'anchor-preserving', len(sub))
    seen = set()
    for e in OLD:
        if e in seen:
            continue
        o = {frozenset(a[x] for x in e) for a in sub}
        block = [t for t in OLD if frozenset(t) in o]
        seen.update(block)
        print('orbit', *block, 'new for', e, *[s for s in site_sets([t for t in OLD if t != e])
                                                if set(e) <= set(s)])


def compare(n):
    # Independently derive all constraints from NEW. Test even non-maximal V.
    pairs = list(combinations(range(n), 2))
    ng = na = np = nc = nv = 0
    for flags in product((0, 1), repeat=len(pairs)):
        edges = [e for e, take in zip(pairs, flags) if take]
        if any(all(e in edges for e in combinations(t, 2)) for t in combinations(range(n), 3)):
            continue
        if n == 4 and not edges:
            continue
        ind, ranks = graph(n, edges, 4)
        ng += 1
        good = {k: {r for r in range(1 << n) if hits(r, ranks[k])} for k in ranks}
        for a, z in product(ind, repeat=2):
            if a not in good[2] or z not in good[2] or a | z not in good[3]:
                continue
            na += 1
            tested = {(y, t, u, w): (off, demands)
                      for y, t, u, w, off, demands in prefixes(ind, ranks, a, z)}
            count = 0
            # Start with the anchored subgraph. Extend it in order y,t,u,w,v.
            rows = dict(x=a, z=z)
            def brute(order, tests):
                if not order:
                    yield rows
                    return
                r = order[0]
                neighbors = [s for s in rows if r+s in NEW or s+r in NEW]
                relevant = [s for s in tests if r in s and set(s) <= set(rows) | {r}]
                for value in ind:
                    if any(value & rows[s] for s in neighbors):
                        continue
                    rows[r] = value
                    if all(reduce(or_, map(rows.get, s)) in good[len(s)] for s in relevant):
                        yield from brute(order[1:], tests)
                    del rows[r]

            for row in brute('ytuw', SETS):
                count += 1
                off, demands = tested[tuple(row[x] for x in 'ytuw')]
                expected = [r['v'] for r in brute('v', SETS)]
                nc += sum(not v & off for v in ind)
                actual = [v for v in ind if not v & off and hits(v, demands)]
                assert actual == expected
                nv += len(actual)
            assert count == len(tested)
            np += count
    print('n graphs anchors prefixes legal-V solutions', n, ng, na, np, nc, nv)


def pools():
    # One dominant class. Bits 0,1 are V units, 2,3,4 are U=W units.
    checked = 0
    for i in range(3):
        for gone in combinations(range(5), i):
            present = 31 ^ sum(1 << j for j in gone)
            for s in SETS:
                if len(s) != i+2:
                    continue
                if i == 0 and ('x' in s or 'z' in s):
                    continue
                if i == 1 and 'x' in s and 'z' in s:
                    continue
                assert (('u' in s or 'w' in s) and present & 28) or ('v' in s and present & 3)
                checked += 1
    print('synthesis unit checks', checked)


if __name__ == '__main__':
    assert __debug__
    sites()
    pools()
    for n in (3, 4):
        compare(n)
