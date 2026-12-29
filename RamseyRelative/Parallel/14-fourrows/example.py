"""Build and audit the wheel example. All labels terminal. Python 3.10+."""
import json
import sys
from itertools import product
from pathlib import Path

from check import MASKS, bits, graph, pack, rows_ok, stable

assert __debug__
BASE = json.loads(Path(__file__).with_name('base.json').read_text())
CORE = pack(range(6, 60))
SHORES = ((2, 3), (4, 5))
TOPS = (
    ((*range(6, 14), *range(22, 35)), (6, 11, *range(35, 41), *range(47, 60))),
    ((*range(14, 22), *range(22, 35)), (15, 18, *range(41, 47), *range(47, 60))),
)


def make():
    edges = {tuple(e): -1 for e in BASE['edges']}
    for i, j, s in BASE['sign']:
        assert edges[i, j] == -1
        edges[i, j] = s

    def edge(x, y, s=-1):
        key = min(x,y), max(x,y)
        assert x != y and key not in edges
        edges[key] = s

    for i, j in product(range(60,63), range(63,66)):
        edge(i, j)
    edge(66, 67)
    for i, shore in enumerate(SHORES):
        for w in shore:
            edge(66+i, w)

    n = 68
    wheels = []
    paths = []
    for w, q, s in BASE['sign']:
        if not (2 <= w < 6 <= q):
            continue
        cycle = [q, *range(n, n+4)]
        n += 4
        wheels.append((w, cycle, s))
        for k, x in enumerate(cycle):
            if k:
                edge(w, x, s ^ (k % 2))
            edge(x, cycle[(k+1) % 5], 1 ^ s ^ (k % 2))
        for x in cycle[1:]:
            for _ in range(2):
                paths.append((x, n))
                edge(x, n)
                edge(x, n+3)
                for j in range(3):
                    edge(n+j, n+j+1)
                for i, shore in enumerate(SHORES):
                    edge(n+3*i, next(a for a in shore if a != w))
                n += 4
    return n, edges, wheels, paths


def audit(n, edges):
    G = graph(n, edges)
    marked, triangles = 0, []
    for (i, j), s in edges.items():
        common = G[i] & G[j]
        assert bool(common) == (s != -1) and stable(G, common)
        marked += bool(common)
        for k in bits(common):
            if k > j:
                assert {s, edges[i,k], edges[j,k]} == {0,1}
                triangles.append((i,j,k))
    assert G[0] == pack(range(1,6)) and edges[0,1] == -1
    for i, j in product(range(2), repeat=2):
        assert edges[2+i,4+j] == (1 ^ i ^ j)
    assert not G[2] & 8 and not G[4] & 32
    print('ambient n, bare, marked, triangles:', n, len(edges)-marked, marked, len(triangles))
    return G, triangles


def possible(edges, triangles, pool, goal):
    # Base only. Including a vertex of a forbidden triple forbids the opposite pair.
    g = graph(60, edges)
    pairs = [[] for _ in g]
    for tri in triangles:
        for x in tri:
            pairs[x].append(tuple(i for i in tri if i != x))

    def visit(P, k, g):
        if k <= 0:
            return True
        left = P
        bound = P.bit_count()
        while left and bound >= k:
            x = left & -left
            left ^= x
            nbr = g[x.bit_length()-1] & left
            if nbr:
                left ^= nbr & -nbr
                bound -= 1
        if bound < k:
            return False
        x = max(bits(P), key=lambda i: ((g[i] & P).bit_count(), len(pairs[i])))
        rest = P ^ (1 << x)
        added = g.copy()
        for i, j in pairs[x]:
            added[i] |= 1 << j
            added[j] |= 1 << i
        return visit(rest & ~g[x], k-1, added) or visit(rest, k, g)

    return visit(pool, goal, g)


def check_wheels(edges, wheels):
    for w, cycle, s in wheels:
        assert edges[w,cycle[0]] == s
        for side in (0, 1):
            values = set()
            for m in range(32):
                for i, x in enumerate(cycle):
                    j = (i+1) % 5
                    k = ((m >> i) & 1) + ((m >> j) & 1)
                    t = edges[tuple(sorted((x,cycle[j])))]
                    if k == (2 if t == side else 0):
                        break
                else:
                    values.add(m & 1)
            assert values == {int(s == side)}


def run():
    n, edges, wheels, paths = make()
    assert len(wheels) == 40 and len(paths) == 320
    if len(sys.argv) > 1:
        assert sys.argv[1:] == ['--json']
        print(json.dumps(dict(n=n, cap=666, root=0, terminal=list(range(n)),
                   edges=sorted(edges), sign=[(*e,s) for e,s in sorted(edges.items()) if s >= 0])))
        return
    G, triangles = audit(n, edges)
    bare = [e for e,t in edges.items() if t == -1 and e[1] < 60]
    triples = [tri for tri in triangles if tri[-1] < 60]
    assert not possible(bare, triples, (1 << 60)-1, 23)
    check_wheels(edges, wheels)
    print('base cap <= 22, forced wheel incidences:', len(wheels))
    free = pack(range(60,66))
    guards = set()
    for x, a in paths:
        assert not set(range(a,a+4)) & guards
        guards.update(range(a,a+4))
        assert G[x] & (15 << a) == (9 << a)
        assert all(edges[a+i,a+i+1] == -1 for i in range(3))
        assert edges[x,a] == edges[x,a+3] == -1
        maximum = [r for r in range(16) if r.bit_count() == 2 and stable(G, r << a)]
        assert set(maximum) == {5, 9, 10} and all(r & 9 for r in maximum)
        for i, shore in enumerate(SHORES):
            anchored = [j for j in range(4) if any(G[w] & (1 << (a+j)) for w in shore)]
            assert anchored == [3*i]
    satellites = {x for _,c,_ in wheels for x in c[1:]}
    assert len(satellites) == 160 and all(sum(x == y for y,_ in paths) == 2 for x in satellites)
    assert set(range(68,n)) == guards | satellites and guards.isdisjoint(satellites)
    b = 21 + len(paths)*2 + 3 + 1
    assert b == 665
    print('guards:', len(paths), 'exterior rank bound', b, 'safe cap bound', b+1)

    for s in (0, 1):
        H = graph(n, [e for e,t in edges.items() if t in (-1,s)])
        assert all(stable(H, r) for r in H)
        base_edges = [e for e,t in edges.items() if t in (-1,s) and e[1] < 60]
        P = ((1 << n)-1) ^ 63
        old = {w: H[w] & P for w in range(2,6)}
        for i, shore in enumerate(SHORES):
            top = pack(TOPS[s][i])
            union = old[shore[0]] | old[shore[1]]
            assert not union & free and top.bit_count() == 21 and not top & ~union
            # Entire path product can avoid any independent outside set.
            # Check the possible projections onto each factor.
            for _,a in paths:
                for r in range(16):
                    if stable(H, r << a) and not (r << a) & union:
                        assert any(not r & t for t in (5, 9, 10))
            assert all(not stable(H, r << 60) or not (r & 7 and r & 56) for r in range(64))
            full = top | (1 << (66+i)) | (7 << 60) | sum(5 << a for _,a in paths)
            assert full.bit_count() == b and stable(H, full | 1)
            # A near missing every local row of any given type.
            for w in shore:
                cut = pack(TOPS[s][1-i]) & ~old[w]
                assert cut.bit_count() == 20
                near = cut | (1 << (67-i)) | (7 << 60) | sum((10 if i == 0 else 5) << a
                                                           for _,a in paths)
                assert stable(H, near) and near.bit_count() == b-1
                assert not near & (old[w] | pack(satellites))
        # Check forced conflicts and exhaust all 5^7 type words (0 denotes empty).
        forced = {w: old[w] & ~pack(satellites) for w in old}
        for w in old:
            assert sum(not forced[w] & f for f in forced.values()) == 1
        from check import EDGES, SITES
        idx = [(SITES.index(i),SITES.index(j)) for i,j in EDGES]
        forced[0] = 0
        words = 0
        for word in product(forced, repeat=7):
            if any(forced[word[i]] & forced[word[j]] for i,j in idx):
                continue
            words += 1
            assert any((m.bit_count() == 2 and types == set()) or
                       (m.bit_count() >= 3 and len(types) <= 1)
                       for m in MASKS for types in [{word[i] for i in bits(m)} - {0}])

        B, D = old[2] & CORE, old[5-s] & CORE
        assert not B & D
        for r in (B,D):
            assert not possible(base_edges, [], CORE & ~r, 21)
        # Printed 05 pivots share all their neighbours.
        assert not rows_ok(H, (7 << 60, B, H[60] | (6 << 60), H[61] | (5 << 60),
                               0, H[62] | (3 << 60), D))
        # Complete free assignment. Check each mask by additive upper bounds.
        rows = (D | H[60], B, D | (1 << 60), B | H[61], 0, B | (1 << 61), D)
        assert rows_ok(H, rows)
        for m in MASKS:
            cut = 0
            for i in bits(m):
                cut |= rows[i]
            rank = max((r << 60).bit_count() for r in range(64)
                       if stable(H, r << 60) and not (r << 60) & cut)
            allowance = b+1 - m.bit_count() - rank - 1 - 2*len(paths)
            assert not possible(base_edges, [], CORE & ~cut, allowance+1)
        print('sign', s, 'both shores blocked for independent rows, both bipartite OK')
        print('type words', 5**7, 'after forced conflicts', words, 'survivors 0')
        print('free rows', [list(bits(r)) for r in rows], 'masks', len(MASKS))


if __name__ == '__main__':
    run()
