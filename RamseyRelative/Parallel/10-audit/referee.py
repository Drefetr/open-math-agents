"""Independent finite controls for Components. No repo imports or randomness."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def subsets(values):
    values = sorted(values)
    for size in range(len(values) + 1):
        yield from map(frozenset, combinations(values, size))


def pair(a, b):
    return min(a, b), max(a, b)


def neighbours(vertices, edges):
    adj = {v: set() for v in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def triangles(vertices, edges):
    return {t for t in combinations(sorted(vertices), 3)
            if all(e in edges for e in combinations(t, 2))}


def site_sets():
    sites = 'xyzuvwt'
    edges = {pair(*e) for e in 'xy yz xv zv yt uv vw wt tu'.split()}
    adj = neighbours(sites, edges)
    assert not triangles(sites, edges)
    independent = {s for s in subsets(sites) if not set(combinations(sorted(s), 2)) & edges}
    assert all(frozenset(row) in independent for row in adj.values())
    assert adj['y'] == set('xzt') and adj['v'] == set('xzuw')
    lists = ('xz xu xw xt yu yv yw zu zw zt uw vt', 'xzu xzw xzt xuw yuw zuw', 'xzuw')
    for k, words in enumerate(lists, 2):
        assert {s for s in independent if len(s) == k} == set(map(frozenset, words.split()))
    assert max(map(len, independent)) == 4
    counts = Counter(map(len, independent))
    print('Independent site sets by size 0..4', *(counts[k] for k in range(5)))


def cores():
    """Build both cores together and derive forbidden sets from adjacency."""
    colours, expected, data = {}, set(), []
    bit = range(2)
    root, p, shores = 0, 1, ((2, 3), (4, 5))

    def add(x, y, sign=None):
        assert x != y and pair(x, y) not in colours
        colours[pair(x, y)] = sign

    def expect(*xyz):
        expected.add(tuple(sorted(xyz)))

    add(root, p)
    for d in bit:
        for u in shores[d]:
            add(root, u, d)
    for i, j in product(bit, repeat=2):
        x, y = shores[0][i], shores[1][j]
        add(x, y, int(i == j))
        expect(root, x, y)
    for d in bit:
        a, c = shores[d], shores[1-d]
        offset = 6 + 40*d
        h = {(s, i, j): offset + 8*s + 4*i + j for s in bit for i in bit for j in range(4)}
        guards = set(range(offset+16, offset+40))
        data.append((a, c, h, guards))
        for (s, i, j), x in h.items():
            add(x, a[i], s)
            if j < 2:
                add(x, c[j], int(i != j))
                expect(x, a[i], c[j])
                if i == 1:
                    add(x, h[s, 0, j], 1-s)
                    expect(x, h[s, 0, j], c[j])
            if s == 0:
                add(x, h[1, 1-i, 1-j if j < 2 else j])
        guard = iter(sorted(guards))
        for i, j, k in product(bit, range(4), range(4)):
            if j < 2 and k < 2:
                continue
            x, y, g = h[0, i, j], h[1, i, k], next(guard)
            add(x, y, 0)
            add(g, x, 1)
            add(g, y, 0)
            add(g, a[1-i])
            expect(x, y, g)
            expect(x, y, a[i])

    vertices = range(86)
    adj = neighbours(vertices, colours)
    tri = triangles(vertices, colours)
    assert tri == expected
    for x, y, z in tri:
        assert not adj[x] & adj[y] & adj[z]
        assert {colours[e] for e in combinations((x, y, z), 2)} == {0, 1}
    bare = {e for e in colours if not adj[e[0]] & adj[e[1]]}
    assert bare == {e for e, s in colours.items() if s is None}
    print('Boundary plus cores: edges, bare, marked, triangles',
          len(colours), len(bare), len(colours)-len(bare), len(tri))
    for a, c, h, guards in data:
        H = set(h.values())
        core = H | guards
        assert all(len(adj[x] & set(shore)) <= 1 for x in core for shore in shores)
        assert all(len(adj[x] & H) == 2 and not adj[x] & guards for x in guards)
        assert not any(g in e and set(e) <= core for g in guards for e in bare)
        inside = [set(e) for e in bare | tri if set(e) <= H]
        blocked = [[set(t) - {w} for t in tri if w in t and set(t) - {w} <= H] for w in c]
        assert all(len(ts) == 2 for ts in blocked)
        counts = Counter()
        for selected in subsets(H):
            if any(e <= selected for e in inside):
                continue
            # A guard is allowed exactly when its h neighbours were not both chosen.
            available = sum(not (adj[g] & H <= selected) for g in guards)
            maximum = len(selected) + available
            assert maximum <= 32
            restrictions = sum(any(e <= selected for e in ts) for ts in blocked)
            if maximum >= 31:
                assert len({s for (s, i, j), x in h.items() if x in selected}) == 1
                assert restrictions >= maximum - 30
            for size in range(30, maximum+1):
                counts[size, restrictions] += comb(available, size-len(selected))
        assert [sum(counts[k, r] for r in range(3)) for k in (32, 31)] == [2, 64]
        for s in bit:
            witness = guards | {x for (t, i, j), x in h.items() if t == s}
            chosen = {e for e, sign in colours.items() if sign in (s, None)}
            assert len(witness) == 32
            assert not chosen & set(combinations(sorted(witness), 2))
            assert all(any(pair(u, w) in chosen for w in a) for u in witness)
            assert all(any(pair(u, w) in chosen for u in witness) for w in c)
        print('Core', a, 'safe counts by 0/1/2 prohibited opposite vertices at sizes 32,31,30',
              *[tuple(counts[k, r] for r in range(3)) for k in (32, 31, 30)])


def deletion(external):
    """All prescribed graphs on five labels and all eligible samples.

    In the second run, add an outside common neighbour, a class of size
    two and a target exclusion. Check exact conditional count polynomials.
    """
    P = range(5)
    universe = set(combinations(P, 2))
    vertices = range(6) if external else P
    outside = {(0, 5), (2, 5)} if external else set()
    # Classes {0},{1},{2},{3,4}, with the last targeting {2}.
    excluded = {(3, 4), (2, 3), (2, 4)} if external else set()
    pool = {3, 4} if external else {4}
    samples = tests = overlaps = laws = 0
    hits = [0, 0, 0]
    for old in subsets(universe):
        G = old | outside
        D = neighbours(vertices, G)
        eligible = {e for e in universe - old - excluded if not D[e[0]] & D[e[1]]}
        old_tri = triangles(vertices, G)
        hist = defaultdict(Counter)
        for R in subsets(eligible):
            samples += 1
            sampled = neighbours(P, R)
            # Reference algorithm scans all triangles, including external ones.
            new_tri = triangles(vertices, G | R) - old_tri
            removed = set()
            for t in new_tri:
                touched = set(combinations(t, 2)) & R
                assert len(touched) >= 2
                removed.update(touched)
            assert triangles(vertices, G | (R - removed)) == old_tri
            for v in P:
                S = sampled[v]
                known = D[v] & set(P)
                assert not S & known
                # Local prediction uses no triangle enumeration.
                triple = {x for x in S if sampled[x] & S}
                opposite = {x for x in S if D[x] & S}
                incident = {x for x in S if sampled[x] & known}
                actual = {x for x in S if pair(v, x) in removed}
                assert actual == triple | opposite | incident
                for i, cause in enumerate((triple, opposite, incident)):
                    hits[i] += len(cause)
                overlaps += len(triple) + len(opposite) + len(incident) - len(actual)
                tests += 1
                inner = len(set(combinations(sorted(S), 2)) & R)
                cross = sum(len(sampled[x] & known) for x in S & pool)
                assert len(actual & pool) <= 2*inner + len(opposite & pool) + cross
                hist[v, frozenset(S)][inner, cross, len(R)-len(S)-inner-cross] += 1

        # Group by the exact star. Test every coefficient of the conditional
        # count polynomial for three disjoint families of remaining edges.
        for v in P:
            assert sum(x == v for x, _ in hist) == 2**sum(v in e for e in eligible)
        for (v, S), observed in hist.items():
            rest = {e for e in eligible if v not in e}
            A = {e for e in rest if set(e) <= S}
            B = {e for e in rest if set(e) & (S & pool) and set(e) & D[v]}
            assert not A & B
            m, n, r = map(len, (A, B, rest - A - B))
            expected = {(i, j, k): comb(m, i)*comb(n, j)*comb(r, k)
                        for i, j, k in product(range(m+1), range(n+1), range(r+1))}
            assert observed == expected
            laws += 1
    assert min(hits) > 0 and overlaps > 0
    print('External pin' if external else 'Unrestricted',
          'samples, stars, conditional tables, losses by cause, excess counts',
          samples, tests, laws, tuple(hits), overlaps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    site_sets()
    cores()
    deletion(False)
    deletion(True)
