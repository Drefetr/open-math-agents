"""Finite controls for 91. Python 3.10+, standard library only."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial

NAMES = '0123456789A'
PORTS = '3d 32 c3 c1 d4 dd 2c d2 4c 1d cc'.split()
ADJ = '478 3489A 489 167 0126 6A 3459 039 012 1267 15'.split()
SITES = dict(zip(NAMES, ADJ))
REQUESTS = {
    'L1': '0359 3459 3489 3589 349A',
    'L2': '1267 267A 678A',
    'L3': '0125 0235 127 1257',
    'L4': '3458 348A 478A 489A',
    'R1': '039A 389A',
    'R2': '016 0126',
    'R3': '023A 026A',
    'R4': '4578 4589',
    'L1 R4': '34589 3489A',
}
PLAN = {f: r.split() for r, fs in REQUESTS.items() for f in fs.split()}


def columns(f):
    return [{PORTS[NAMES.index(i)][j] for i in f} for j in (0, 1)]


def table():
    for v, vs in SITES.items():
        assert v not in vs and all(v in SITES[w] for w in vs)
        assert not any(w in SITES[u] for w, u in combinations(vs, 2))
    for j, expected in enumerate([{'12', '13', '34'}, {'12', '24', '34'}]):
        pairs = {''.join(sorted(columns(x+y)[j])) for x in NAMES for y in SITES[x]}
        assert all(len(t) == 2 for t in pairs)
        assert {t for t in pairs if t.isdigit()} == expected
    assert [i for i, row in zip(NAMES, PORTS) if row.isdigit()] == ['1']
    masks = set()
    for n in range(1 << 11):
        f = ''.join(x for i, x in enumerate(NAMES) if n >> i & 1)
        if all(x not in SITES[y] for x, y in combinations(f, 2)):
            masks.add(f)

    # Independent traversal by branching on the last available vertex.
    def branch(vs):
        if not vs:
            yield ''
            return
        v = vs[-1]
        yield from branch(vs[:-1])
        for f in branch(''.join(w for w in vs[:-1] if w not in SITES[v])):
            yield f+v

    assert set(branch(NAMES)) == masks
    hist = Counter(map(len, masks))
    assert hist == dict(enumerate([1, 11, 37, 48, 22, 2]))
    assert set(PLAN) <= masks and len(PLAN) == 26
    for f in masks:
        cols = columns(f)
        need = max(0, len(f)-1-sum(bool(c & set('cd')) for c in cols))
        req = PLAN.get(f, [])
        assert need == len(req)
        for side, digit in req:
            assert set('cd') <= cols[side == 'R'] and all(digit in c for c in cols)
        if need == 2:
            assert f in ('34589', '3489A') and cols == [set('14cd')]*2
    print('sites', *(hist[i] for i in range(6)), 'requests', len(PLAN))


def allowed(a, b, plan=PLAN):
    """Compatibility of ONE anchor pair. a,b are its sets of table digits."""
    if '3' in a and '2' in b:
        return False
    for f, req in plan.items():
        l, r = columns(f)
        left = any(s == 'L' and i in a for s, i in req)
        right = any(s == 'R' and i in b for s, i in req)
        if left and right or (left or right) and not (a & l and b & r):
            return False
    return True


def types():
    def legal(t, forbidden):
        return not any(set(s) <= t for s in forbidden.split())
    for double in (False, True):
        plan = PLAN.copy()
        if double:
            for f in ('34589', '3489A'):
                plan[f] = ['L1', 'L4']
        codes = [set(t) for n in range(5) for t in combinations('1234', n)]
        accepted = []
        for a, b in product(codes, repeat=2):
            if not (legal(a, '12 13 34') and legal(b, '12 24 34')):
                continue
            ok = allowed(a, b, plan)
            assert ok == (a == b and (len(a) <= 1 or double and a == set('14')))
            if ok:
                accepted.append(''.join(sorted(a)) or '-')
        print('same-side' if double else 'split', *accepted)
    # Quantify old mates and gadgets independently of the site enumeration.
    bits = [0, 1]
    for l, r, u, v in product(bits, repeat=4):
        def possible(x, y, g):
            return any(not (x and i or y and j or (x or i) and u or (y or j) and v)
                       for i, j in product(bits, repeat=2) if i+j == g)
        universal = all(possible(x, y, g) for x, y, g in product(bits, repeat=3)
                        if not (x and l or y and r or x and y))
        assert universal == (not (u and v) and (not (u or v) or l and r))


# Small undirected graphs on consecutive integers. All rows use original labels.
def edge(g, i, j):
    assert i != j and j not in g[i]
    g[i].add(j)
    g[j].add(i)


def add(g, row=()):
    g.append(set())
    i = len(g)-1
    for j in row:
        edge(g, i, j)
    return i


def independent(g, s):
    return all(not (g[x] & s) for x in s)


def alpha(g, vertices=None):
    """Include/exclude with memoization. Return an actual maximum."""
    adj = [sum(1 << y for y in row) for row in g]
    if vertices is None:
        vertices = range(len(g))

    @cache
    def solve(s):
        if not s:
            return 0
        nodes = []
        t = s
        while t:
            nodes.append((t & -t).bit_length()-1)
            t &= t-1
        # Some maximum includes any specified vertex of degree zero or one.
        for i in nodes:
            if (s & adj[i]).bit_count() <= 1:
                return (1 << i) | solve(s & ~(adj[i] | (1 << i)))
        u = max(nodes, key=lambda v: (s & adj[v]).bit_count())
        rest = s ^ (1 << u)
        return max(solve(rest & ~adj[u]) | (1 << u), solve(rest), key=int.bit_count)

    m = solve(sum(1 << i for i in vertices))
    solve.cache_clear()
    result = {i for i in range(len(g)) if m >> i & 1}
    assert independent(g, result)
    return result


def elimination(g):
    """Second computation by eliminating Boolean variables in a sum of factors.
    A violated edge costs more than the total possible gain from vertices."""
    n = len(g)
    scopes = [set(row) for row in g]
    live = set(range(n))
    factors = [(1 << i, {0: 0, 1 << i: 1}) for i in live]
    for i in live:
        for j in g[i]:
            if i < j:
                a, b = 1 << i, 1 << j
                factors.append((a+b, {0: 0, a: 0, b: 0, a+b: -n-1}))
    while live:
        u = min(live, key=lambda v: (len(scopes[v]), v))
        live.remove(u)
        bit = 1 << u
        active = [(s, t) for s, t in factors if s & bit]
        factors = [(s, t) for s, t in factors if not s & bit]
        for w in scopes[u]:
            scopes[w] = (scopes[w] | scopes[u]) - {u, w}
        scope = sum(1 << w for w in scopes[u])
        tab, x = {}, scope
        while True:
            tab[x] = max(sum(t[(x | y) & s] for s, t in active) for y in (0, bit))
            if x == 0:
                break
            x = (x-1) & scope
        factors.append((scope, tab))
    return sum(t[0] for s, t in factors)


def rank(g, k):
    assert all(independent(g, row) for row in g)
    assert len(alpha(g)) == k == elimination(g)


def expose(g, c, d, p, chosen=None):
    rank(g, p)
    assert d in g[c]
    e = set(range(len(g))) - {c, d}
    l, r = g[c]-{d}, g[d]-{c}
    t = e-l-r
    a = chosen if chosen is not None else alpha(g, t)
    assert len(a) == p-1 and a <= t and independent(g, a)
    return g, e, t, a, {'c': l, 'd': r}


def merge(left, right, pi, p):
    g, blocks = [], []
    for graph, e, t, anchors, rows in (left, right):
        assert all(independent(graph, row) for row in rows.values())
        assert all(rows[i] <= t for i in '1234')
        ids = {u: add(g) for u in sorted(e)}
        for u in e:
            for v in graph[u] & e:
                if u < v:
                    edge(g, ids[u], ids[v])
        blocks.append((ids, rows))
    assert set(pi) == left[3] and set(pi.values()) == right[3]
    for a, b in pi.items():
        x, y = blocks[0][0][a], blocks[1][0][b]
        add(g, g[x] | g[y])
        edge(g, x, y)
    sites = {s: add(g, [ids[u] for (ids, rows), k in zip(blocks, port) for u in rows[k]])
             for s, port in zip(NAMES, PORTS)}
    for x in NAMES:
        for y in SITES[x]:
            if x < y:
                edge(g, sites[x], sites[y])
    assert len(g) == len(left[0])+len(right[0])+p+6
    rank(g, 2*p+1)
    print('orders', len(left[0]), len(right[0]), '->', len(g), 'alpha', 2*p+1)


def literal(side):
    # Four z's are 2..5, x,y are 6,7. Anchor blocks start at 8.
    g = [set() for _ in range(17)]
    edge(g, 0, 1)
    blocks = [{8, 9, 10}, {11, 12}, {13, 14}, {15, 16}]
    if side:
        blocks = [{14, 15, 16}, {12, 13}, {10, 11}, {8, 9}]
    for i, block in enumerate(blocks):
        edge(g, 0, i+2)
        for t in block:
            edge(g, i+2, t)
    for u in (2, 5):
        edge(g, 6, u)
    for u in ((2, 4) if side else (3, 5)):
        edge(g, 7, u)
    edge(g, 6, min(blocks[1]))
    edge(g, 7, min(blocks[3 if side else 2]))
    ex = expose(g, 0, 1, 10, set(range(8, 17)))
    rows = ex[4]
    for i in range(4):
        rows[str(i+1)] = g[i+2] & ex[2]
    overlaps = {i+j for i, j in combinations('1234', 2) if rows[i] & rows[j]}
    assert overlaps == ({'14', '13'} if side else {'14', '24'})
    return ex


def subdivision(lengths):
    g = [set() for _ in range(4)]
    for (x, y), n in zip(combinations(range(4), 2), lengths):
        for _ in range(n-1):
            x = add(g, [x])
        edge(g, x, y)
    v = set(range(len(g)))
    for i in v:
        for j in g[i]:
            if i < j:
                assert len(g[i])+len(g[j]) <= 5
                assert len(alpha(g, v-g[i]-g[j])) == 9
    ex = expose(g, 0, 4, 10)
    rows = ex[4]
    single = [g[x] & ex[2] for x in sorted(rows['c'] | rows['d'])]
    assert len(single) == 3 and all(len(b) == 1 for b in single)
    assert len(set.union(*single)) == 3 and set.union(*single) <= ex[3]
    x, y, z = (next(iter(b)) for b in single)
    spare = min(ex[3]-{x, y, z})
    rows.update({'1': {x, spare}, '4': {x, spare}, '2': {y}, '3': {z}})
    return ex, [x, spare, y, z]+sorted(ex[3]-{x, spare, y, z})


def examples():
    g = [set() for _ in range(10)]
    edge(g, 0, 1)
    for i in range(2, 6):
        edge(g, 0, i)
        edge(g, i, i+4)
    ex = expose(g, 0, 1, 5)
    for i in range(1, 5):
        ex[4][str(i)] = {i+5}
    merge(ex, ex, {x: x for x in ex[3]}, 5)
    # Same-side double with a genuine 14 overlap.
    edge(g, 5, 6)
    ex = expose(g, 0, 1, 5)
    for i in range(1, 5):
        ex[4][str(i)] = g[i+1] & ex[2]
    assert ex[4]['1'] & ex[4]['4'] == {6}
    merge(ex, ex, {x: x for x in ex[3]}, 5)

    left, right = literal(0), literal(1)
    pi = {i: 24-i for i in left[3]}
    def code(exposure, x):
        return {i for i in '1234' if x in exposure[4][i]}
    assert not all(allowed(code(left, x), code(right, x)) for x in pi)
    assert all(allowed(code(left, x), code(right, pi[x])) for x in pi)
    choices = {x: {y for y in right[3] if allowed(code(left, x), code(right, y))}
               for x in left[3]}
    def count(xs, ys):
        if not xs:
            return 1
        x = min(xs)
        return sum(count(xs-{x}, ys-{y}) for y in choices[x] & ys)
    total = count(left[3], right[3])
    assert total == factorial(3)*factorial(2)**3
    print('literal matchings', total)
    merge(left, right, pi, 10)

    left, a = subdivision([7, 5, 3, 3, 3, 3])
    right, b = subdivision([5, 5, 5, 3, 3, 3])
    b[0], b[1] = b[1], b[0]
    merge(left, right, dict(zip(a, b)), 10)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('enable Python assertions')
    table()
    types()
    examples()
