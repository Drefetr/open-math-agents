"""Diagnostics for ClearingTriples. No Ramsey tables."""
from itertools import combinations
from random import Random
from selective_targets import sides, subsets, safe, data


def edge(x, y):
    return frozenset((x, y))


def components(E, z):
    adj = {next(iter(e-{z})): set() for e in E if z in e}
    for x, y in E:
        if x in adj and y in adj:
            adj[x].add(y)
            adj[y].add(x)
    unseen = set(adj)
    while unseen:
        root = unseen.pop()
        if not adj[root]:
            continue
        colour = {root: 0}
        todo = [root]
        ok = True
        while todo:
            x = todo.pop()
            for y in adj[x]:
                if y not in colour:
                    colour[y] = 1-colour[x]
                    unseen.remove(y)
                    todo.append(y)
                elif colour[y] == colour[x]:
                    ok = False
        yield colour, ok


def clear(V, E, pins):
    E = E.copy()
    while True:
        moves = []
        for z in sorted(V):
            for col, ok in components(E, z):
                keep = {col[x] for x in col if edge(x, z) in pins}
                if ok and len(keep) <= 1:
                    shore = next(iter(keep), 0)
                    moves.append({edge(z, x) for x in col if col[x] != shore})
        if not moves:
            return E
        old, bare = data(V, E)
        E -= moves[0]
        new, now = data(V, E)
        assert pins <= E and bare <= now and new < old
        assert all(sides(t) & now for t in old-new)


def test(V, E, targets):
    # Each target has a separate independent label seeing its two ends.
    tri, F = data(V, E)
    O = F.copy()
    for t in tri:
        if not sides(t) & targets:
            O |= sides(t)
    J = O | targets
    links = {z: list(components(J, z)) for z in V}
    tips, ends = set(), set()
    good = True
    for e in targets:
        x, y = sorted(e)
        for z in V-e:
            for col, ok in links[z]:
                if not e <= col.keys():
                    continue
                if not ok:
                    tips.add((z, frozenset([e])))
                    continue
                for a, b in combinations(col, 2):
                    f, g = edge(a, z), edge(b, z)
                    if col[a] != col[b] and f in targets and g in targets:
                        tips.add((z, frozenset([e, f, g])))
        D = []
        for u, v in [(x, y), (y, x)]:
            opp = set()
            for col, ok in links[u]:
                if v in col:
                    good &= ok
                    opp |= {edge(u, w) for w in col if col[w] != col[v]}
            D.append(opp & targets)
        for f in D[0]:
            for g in D[1]:
                assert len({e, f, g}) == 3
                ends.add((x, frozenset([e, f, g])))
    c = max(len(S)+sum(not e <= S for e in targets)
            for S in subsets(V) if safe(S, F | tri))
    stats = [0]*5
    for A in subsets(sorted(targets, key=sorted)):
        raw = data(V, O | A)[0]
        if any(sides(t) & A for t in raw) and len(A) in (1, 2):
            stats[len(A)] += 1
        for L in ([tips, ends] if good else [tips]):
            Z = {v for v, Q in L if Q <= A}
            stats[0] += 1
            stats[3] += bool(Z)
            stats[4] += good and bool(ends) and L is ends and bool(Z)
            pins = {e for e in A if not e & Z}
            out = clear(V-Z, {e for e in O | A if not e & Z}, pins)
            T, bare = data(V-Z, out)
            assert pins <= bare
            assert all(len(S)+len(A) <= c for S in subsets(V-Z)
                       if safe(S, T | bare))
    return stats


def control(B, m):
    V = set(range(B))
    E, paths, cells = set(), [], []

    def fresh():
        v = len(V)
        V.add(v)
        return v

    def path(x, y):
        u, v = fresh(), fresh()
        E.update([edge(x, u), edge(u, v), edge(v, y)])
        paths.append((x, u, v, y))

    for i in range(B):
        block = []
        for _ in range(m):
            a, u, v, b, z, w = cell = [fresh() for _ in range(6)]
            cells.append(cell)
            block.append((a, b))
            E.update(edge(z, x) for x in cell[:4])
            E.update([edge(a, u), edge(u, v), edge(v, b)])
            E.update([edge(i, a), edge(i, b)])
            for x, y in combinations(cell, 2):
                if (x, y) != (a, b):
                    path(x, y)
        for a, b in block:
            for p, q in block:
                E.add(edge(a, q))
                if a != p:
                    path(a, q)
    T, F = data(V, E)
    assert len(T) == 4*m*B+B*m*m
    U = V-set(range(B))
    J = {e for e in E if e <= U}
    tri, bare = data(U, J)
    assert len(tri) == 4*m*B and len(bare-F) == B*m*(m-1)
    P = {edge(a, b) for a, u, v, b, z, w in cells}
    S = set()
    for j, (a, u, v, b, z, w) in enumerate(cells):
        S.update([a, b] if j % m == 0 else [w])
    for x, u, v, y in paths:
        assert not {x, y} <= S
        S.add(v if x in S else u)
    assert len(S) == len(paths)+m*B+B and safe(S, T | F)
    for A in subsets(range(B)):
        pins = {edge(a, b) for j, (a, u, v, b, z, w) in enumerate(cells)
                if j//m in A}
        raw = (J-P) | pins
        t, f = data(U, raw)
        assert safe(S, t | f)
        assert sum(bool(sides(h) & pins) for h in t) == m*len(A)
        for a, u, v, b, z, w in cells:
            raw -= {edge(z, a), edge(z, v)}
        t, f = data(U, raw)
        assert not t and pins <= f
    print("Control labels, cells per label, tight cap:", B, m, len(S))


if __name__ == "__main__":
    rng = Random(151)
    V = frozenset(range(7))
    stats = [0]*5
    for _ in range(100):
        E = {e for e in sides(V) if rng.random() < .46}
        if any(sides(a) <= E for a in combinations(V, 4)):
            continue
        T, F = data(V, E)
        if T:
            targets = set(rng.sample(sorted(E-F, key=sorted), min(5, len(E-F))))
            stats = [x+y for x, y in zip(stats, test(V, E, targets))]
    print("Outputs, raw one/two draws with pins in triangles, charged, end charges:", stats)
    assert all(stats)
    control(3, 2)
    control(4, 4)
