"""Small planted witnesses adapted from ../../Components/plant.py.
No probabilistic separation here. No assertion of global safety or completeness
of the planted top list. Use Python 3.10+ with assertions.
"""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from Components.forcing import tree
from Bipartite.example_host import bits, slots, clauses, mate, local
from replay import EDGES


def verify(n, s, t, deficit):
    b = n + s
    m = b - 2
    adj, col = [], {}

    def fresh(count):
        labels = list(range(len(adj), len(adj)+count))
        adj.extend(set() for _ in labels)
        return labels

    def edge(x, y, colour=-1):
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
        col[min(x, y), max(x, y)] = colour

    def sign(x, y):
        return col[min(x, y), max(x, y)]

    v, p = fresh(2)
    shores = [fresh(2) for _ in bits]
    link = sum(shores, [])
    edge(v, p)
    for d in bits:
        for w in shores[d]:
            edge(v, w, d)
    for i, j in product(bits, repeat=2):
        edge(shores[0][i], shores[1][j], 1^i^j)
    path = fresh(2*s)
    for i, j in zip(path, path[1:]):
        edge(i, j)
    bulk = [fresh(n) for _ in bits]
    special, ordinary = [], []
    for side, count in zip(bulk, [2 + deficit, 2]):
        groups = [side[i*count:(i+1)*count] for i in bits]
        special.append(groups)
        ordinary.append(side[2*count:])
        for shore, group in zip(shores, groups):
            for i, x in enumerate(group):
                edge(shore[i % 2], x)
    blockers = [fresh(deficit) for _ in bits]
    for group, points in zip(blockers, special[0]):
        for q, x in product(group, points):
            edge(q, x)

    # Model a connected cross graph using just bare pairs. Both remaining
    # ordinary parts stay connected after either set of designations is lost.
    a0, a1 = ordinary
    for i, x in enumerate(a1):
        edge(x, a0[i % len(a0)])
        edge(x, a0[(i+1) % len(a0)])
    for i in bits:
        for j, x in enumerate(sum(special[i], [])):
            edge(x, ordinary[1-i][j])
    edge(path[0], a1[0])

    # All blocker and link choices in the plus-dominant case (no outsiders).
    # The path contributes at most s. Even charging one root or p is valid.
    budgets = 0
    for select in product(bits, repeat=2*deficit + 4):
        chosen = {x for x, v0 in zip(link + sum(blockers, []), select) if v0}
        excluded = set().union(*(adj[x] for x in chosen)) & set(bulk[0])
        assert len(chosen) <= len(excluded)
        r = len(chosen - set(link))
        if r:
            assert len(excluded) >= r + 2
        budgets += 1

    witnesses, fills = [], []
    for a, c in (shores, shores[::-1]):
        # Imported core of Bipartite/Example.md. Use both choices of sign.
        h = dict(zip(product(bits, bits, range(4)), fresh(16)))
        g = dict(zip(clauses, fresh(len(clauses))))
        for (k, i, j), x in h.items():
            edge(x, a[i], k)
            if j < 2:
                edge(x, c[j], i^j)
                if i == 0:
                    edge(x, h[k, 1, j], 1-k)
            if k == 0:
                edge(x, h[1, 1-i, mate(j)])
        for (i, j, k), guard in g.items():
            r, l = h[0, i, j], h[1, i, k]
            edge(r, l, 0)
            edge(guard, a[1-i])
            edge(guard, r, 1)
            edge(guard, l, 0)
        pairs = []
        for u, w in combinations(path, 2):
            if w not in adj[u]:
                x, y = fresh(2)
                edge(x, y)
                edge(x, a[0])
                edge(y, a[1])
                edge(x, u)
                edge(y, w)
                pairs.append((x, y))
        f = fresh(b-1-32-len(pairs))
        assert len(f) >= 10
        for i, x in enumerate(f):
            edge(x, a[i%2])
        fills.append(f)

        def plant(k, u):
            return ({u} | set(f) | set(g.values()) |
                    {h[k, i, j] for i, j in slots} |
                    {x if x not in adj[u] else y for x, y in pairs})

        witnesses.append([{u:plant(k, u) for u in path} for k in bits])

    targets = []
    blocked = set()
    pins = [(path[2*j], path[2*((j+1)%s)+1]) for j in range(s)]
    assert all(y not in adj[x] for x, y in pins)
    for j in bits:
        pool = ordinary[j]
        groups = []
        if j == 1:
            groups.append((pool[:1], False))
            pool = pool[1:]
        groups += [(pool[i:i+t], False) for i in range(0, len(pool), t)]
        groups += [(list(pair), True) for pair in zip(*special[j])]
        for group, designated in groups:
            f = fresh(b-len(group))
            fills.append(f)
            for w, x in zip(link, f):
                edge(w, x)
            pairs = []
            if not designated:
                for l, r in tree(group):
                    x, y = fresh(2)
                    edge(x, y)
                    pairs.append((x, y))
                    for u in l:
                        edge(x, u)
                    for u in r:
                        edge(y, u)
            for i, u in enumerate(f+sum((list(pair) for pair in pairs), [])):
                blocked.add(u)
                for x in pins[i%s]:
                    edge(u, x)
            if designated:
                targets.append((set(group), set(f)|set(group)))
            else:
                for u in group:
                    targets.append(({u}, {u}|set(f)|
                                    {x if x not in adj[u] else y for x, y in pairs}))
    P = set(range(6, len(adj)))
    X = set(path+sum(bulk, []))
    marks = 0
    for (x, y), c in col.items():
        common = adj[x] & adj[y]
        assert bool(common) == (c >= 0)
        for z in common:
            assert not adj[z] & common
            assert {c, sign(z, x), sign(z, y)} == {0, 1}
        marks += c >= 0
    checks = removed = 0
    for d, k in product(bits, repeat=2):
        def row(x):
            return {u for u in adj[x] & P if sign(u, x) in (-1, k)}

        def free(labels):
            return not any(row(x) & labels for x in labels)

        a, ap = map(row, shores[d])
        z = P - (a|ap)
        support = X & z
        vrow = set(path[::2]) | (set(bulk[0]) & z)
        yrow = support-vrow
        assert len(vrow) == m - deficit and len(yrow) == m
        assert free(vrow) and free(yrow)
        seen = {path[0]}
        pending = list(seen)
        while pending:
            more = (row(pending.pop()) & support) - seen
            seen.update(more)
            pending.extend(more)
        assert seen == support
        forced = set()
        for x, top in witnesses[d][k].items():
            assert top & z == {x}
            forced.add(x)
        assert forced == set(path)
        for u in blocked:
            assert row(u) & forced & yrow and row(u) & forced & vrow
        for labels, top in targets:
            outside = (top & z) - blocked
            assert outside == labels & z and len(outside) == 1
            forced |= outside
        assert forced == support
        # Both flips of the forced connected subgraph. The reverse puts
        # a whole lower trace into V. The forward flip has the active top.
        assert yrow <= z and len(yrow) == m and free(yrow)
        active = set(bulk[0]) | set(path[::2])
        assert not active & yrow and active - vrow == set(special[0][d])
        lower = vrow | set(blockers[d])
        assert len(lower) == m and lower <= z and free(lower)
        assert all(active - vrow <= row(q) for q in blockers[d])

        K = set(special[0][d][:2])
        choices = [x for x in ordinary[1] if not row(x) & K]
        assert len(choices) >= 3
        K.update(choices[:3])
        T = {special[1][d][0]}
        for f in fills:
            K.update(f[:3])
            T.add(f[3])
        sites = (a, yrow, ap, K, vrow, K, T)
        assert all(map(free, sites))
        assert all(not sites[i] & sites[j] for i, j in EDGES)
        assert not lower & K
        q = blockers[d][0]
        assert not row(q) & (T | vrow)
        augmented = K | {q}
        assert augmented & lower == {q}
        assert row(q) & K == active & K == set(special[0][d][:2])
        assert all(len(set(f) & K) == 3 for f in fills)
        assert len(K & set(bulk[1])) == 3
        early = [active, set(bulk[1]) | set(path[1::2])]
        early += [top for _, top in targets]
        for i in bits:
            early.extend(witnesses[i][k].values())
        for top in early:
            assert len(top) == b and free(top)
            assert top & a and top & ap and top & support
            assert top & (vrow | T) and len(top & K) >= 2
            checks += 1
            for x in top:
                near = top - {x}
                assert near & K and near & (a | ap)
                removed += 1
    print(n, s, t, deficit, len(adj), len(col), marks, budgets, checks, removed)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert local() == [2, 64]
    print('n s t d vertices edges marked budgets tops deletions')
    for args in [(64, 3, 12, 1), (81, 4, 11, 1), (100, 5, 16, 2), (128, 6, 19, 5)]:
        verify(*args)
