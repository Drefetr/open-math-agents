"""Small support-sensitive regressions for AlternativeTips."""
from shared_diamond_payments import forbidden, sets, safe


def rank(vertices, fs):
    # Frozen constraints. Removing a point discharges every incident constraint.
    memo = {}

    def visit(rest):
        if not rest:
            return 0
        if rest not in memo:
            q = min(rest, key=len)
            memo[rest] = 1 + min(visit(frozenset(e for e in rest if v not in e))
                                 for v in q)
        return memo[rest]

    return len(vertices) - visit(frozenset(fs))


def realization(m, pairs, edges):
    tokens = set(range(m))
    s = tokens - set(sum(pairs, ()))
    f = {frozenset(e) for e in edges}
    assert forbidden(tokens, edges) == f
    assert {e for e in f if not e & s} == set(map(frozenset, pairs))
    h = rank(tokens, f)
    p, t = set(), set()
    graph = [tuple(e) for e in f if e <= s]
    phys = {j: str(j) for j in s}
    requests = {j: set() for j in tokens}
    pay = {}
    graph = [(str(a), str(b)) for a, b in graph]
    for i, (u, v) in enumerate(pairs):
        x, y, a, b, z = [c + str(i) for c in 'xyabz']
        p.update([x, y])
        t.update([a, b])
        pay.update({x: a, y: b})
        phys[u] = phys[v] = z
        requests[u].add(x)
        graph.extend([(x, a), (y, b), (z, a), (z, y), (a, y)])
        for j in s:
            if {u, j} in f:
                graph.append((str(j), x))
            if {v, j} in f:
                graph.append((str(j), b))
                requests[j].add(y)
    fresh = set(phys.values())
    gates = ['g' + str(j) for j in sorted(s)]
    for g in gates:
        p.add(g)
        for c in 'lr':
            t.add(c + g)
            graph.append((g, c + g))
    for z in fresh:
        g = gates[0] if z.startswith('z') else 'g' + z
        t.add('f' + z)
        graph.extend([(g, z), (g, 'f' + z), (z, 'f' + z)])
    all_v = p | t | fresh
    orig = forbidden(all_v, graph)
    opened = forbidden(all_v - p, graph)
    assert len(p) == m and len(fresh) == m - len(pairs)
    assert all(not set(e) <= p for e in graph)
    assert safe(t, opened) and rank(all_v - p, opened) == len(t)
    assert rank(all_v, orig) == len(t) + h
    for j in sets(tokens):
        xs = set().union(*(requests[i] for i in j))
        zs = {phys[i] for i in j}
        restored = (t - {pay[x] for x in xs}) | xs | zs
        works = len(zs) == len(j) and safe(restored, orig)
        assert works == safe(j, f)
    print('bill, physical, cap drop:', m, len(fresh), h)


def savings():
    # Overlapping requests. Point a pays x,y,z and b pays u,v.
    requests = ['xy', 'xyu', 'yz', 'zuv']
    forest = ['xy', 'yz', 'uv']
    edges = [(0, 1), (1, 2), (2, 3)]
    # Use bare stars at the two payment points.
    pivots = set('xyzuv')
    t = set('ab')
    candidates = set('0123')
    graph = [(str(i), str(j)) for i, j in edges]
    for x in pivots:
        graph.append((x, 'a' if x in 'xyz' else 'b'))
    fs = forbidden(pivots | t | candidates, graph)
    for j in sets(range(4)):
        if any(set(e) <= j for e in edges):
            continue
        xs = set(''.join(requests[i] for i in j))
        paid = {v for x, v in graph if x in xs}
        r = (t - paid) | xs | set(map(str, j))
        assert safe(r, fs)
        credits = sum(any(set(e) <= set(requests[i]) for i in j) for e in forest)
        assert len(r) - len(t) >= len(j) + credits


if __name__ == '__main__':
    for m, pairs in [(5, [(0, 1)]), (8, [(0, 1), (4, 5)])]:
        realization(m, pairs, [(j, (j+1) % m) for j in range(m)])
    realization(6, [(0, 1)], [(j, (j+1) % 5) for j in range(5)])
    realization(7, [(0, 1)], [(0, 1), (0, 2), (0, 3), (1, 4),
                              (1, 5), (2, 4), (3, 5), (3, 6)])
    savings()
    print('All simultaneous decodings and forest credits passed.')
