"""Signed contact implications and sharp local examples. Python 3.10+, -B."""
from itertools import combinations, combinations_with_replacement, product
from contextlib import redirect_stdout
from io import StringIO
from completion import demand_case
from opposite import verify, W, R, B, link, mask, vertices, simple_tf, graph
from Alternating.split import attach, augment, independent, edge


def implications(points, rules):
    # A rule (x,y,d) forbids value d at both ends.
    adj = {(x, d): set() for x in points for d in range(2)}
    for x, y, d in rules:
        adj[x, d].add((y, 1-d))
        adj[y, d].add((x, 1-d))
    return adj


def close(adj, seeds):
    reached = set(seeds)
    todo = list(reached)
    while todo:
        for t in adj[todo.pop()]:
            if t not in reached:
                reached.add(t)
                todo.append(t)
    return reached


def valid(rules, values):
    return all(not values[x] == d == values[y] for x, y, d in rules)


def solve(points, rules):
    adj = implications(points, rules)
    fixed = set()
    for x in sorted(points):
        if (x, 0) in fixed or (x, 1) in fixed:
            continue
        for d in range(2):
            trial = fixed | close(adj, [(x, d)])
            if not any((y, 1-k) in trial for y, k in trial):
                fixed = trial
                break
        else:
            return None
    result = dict(fixed)
    assert len(result) == len(points) and valid(rules, result)
    return result


def walk_conflict(points, rules):
    adj = implications(points, rules)
    return any(all((x, 1-d) in close(adj, [(x, d)]) for d in range(2)) for x in points)


def brute():
    points = list(range(4))
    pairs = list(combinations_with_replacement(points, 2))
    yes = no = 0
    for labels in product([-1, 0, 1], repeat=len(pairs)):
        rules = [(x, y, d) for (x, y), d in zip(pairs, labels) if d >= 0]
        ok = any(valid(rules, z) for z in product(range(2), repeat=4))
        assert ok == (solve(points, rules) is not None) == (not walk_conflict(points, rules))
        yes += ok
        no += not ok
    print('Four points with optional loops, feasible, infeasible', yes, no)


def five():
    # Every smaller graph can be padded by isolated vertices.
    points = list(range(5))
    pairs = list(combinations(points, 2))
    total = different = 0
    for labels in product([-1, 0, 1], repeat=len(pairs)):
        rules = [(x, y, d) for (x, y), d in zip(pairs, labels) if d >= 0]
        if not simple_tf(graph(5, [(x, y) for x, y, _ in rules])):
            continue
        good = [z for z in product(range(2), repeat=5) if valid(rules, z)]
        assert good
        # The obstruction needs two individually fixed, opposite values.
        # A bipartite component can instead force inequality with both orientations.
        fixed = {good[0][x] for x in points if all(z[x] == good[0][x] for z in good)}
        assert len(fixed) <= 1
        different += any(all(z[x] != z[y] for z in good) for x, y in pairs)
        total += 1
    print('Five marked contacts, labelled triangle-free systems, forced inequality, forced orientation', total, different, 0)


def six():
    # Up to relabelling, the only way to attach a sixth point to C5
    # is to choose zero, one or two nonconsecutive neighbours.
    cycle = [(i, (i+1) % 5) for i in range(5)]
    for deg in range(3):
        edges = cycle + [(5, i) for i in (1, 4)[:deg]]
        assert simple_tf(graph(6, edges))
        states = forced = 0
        for labels in product(range(2), repeat=len(edges)):
            rules = [(x, y, d) for (x, y), d in zip(edges, labels)]
            good = [z for z in product(range(2), repeat=6) if valid(rules, z)]
            assert good
            fixed = [i for i in range(6) if all(z[i] == good[0][i] for z in good)]
            opposite = [(i, j) for i, j in combinations(fixed, 2) if good[0][i] != good[0][j]]
            assert all((i, j) in edges or (j, i) in edges for i, j in opposite)
            states += 1
            forced += bool(opposite)
        print('Six contacts, extra degree, colourings, forced opposite, nonadjacent', deg, states, forced, 0)


def compatible(host, H, compact=False):
    """Use all triangle clauses, without trace pruning."""
    P = (1 << len(host))-64
    flags = {(w, x) for w in W for x in vertices((H[0][w] ^ H[1][w]) & P)}
    D = {e: list(vertices(host[e[0]] & host[e[1]] & P)) for e in link}
    colour = {e: int(bool(H[1][e[0]] >> e[1] & 1)) for e in link}
    h0 = {(w, x): int(bool(H[1][w] >> x & 1)) for w, x in flags}
    horiz = []
    for w in W:
        for x, y in combinations(vertices(host[w] & P), 2):
            if host[x] >> y & 1:
                assert (w, x) in flags and (w, y) in flags
                assert (H[0][x] ^ H[1][x]) >> y & 1
                k = int(bool(H[1][x] >> y & 1))
                horiz.append(((w, x), (w, y), k))
    assert valid(horiz, h0)
    if compact:
        for w in W:
            fl = sorted(i for i in flags if i[0] == w)
            assert len(fl) == 6
            local = [r for r in horiz if r[0][0] == w]
            sols = [dict(zip(fl, z)) for z in product(range(2), repeat=6)
                    if valid(local, dict(zip(fl, z)))]
            assert len(sols) == 3
            for e in link:
                if w in e:
                    x, = D[e]
                    assert all(h[w, x] == 1-colour[e] for h in sols)

    # Section 1 with the full opposite edge list. Compare pins with
    # propagation paths before pinning, for both directions on each shore.
    blocked = 0
    for s, w in product(range(2), W):
        anchors = B if w in R else R
        fl = [i for i in flags if i[0] == w]
        rules = [(i, j, int(k == s)) for i, j, k in horiz if i[0] == w]
        forbidden = [i for i in fl if any(H[s][u] >> i[1] & 1 for u in anchors)]
        direct = solve(fl, rules + [(i, i, 1) for i in forbidden])
        adj = implications(fl, rules)
        conflict = any((j, 1) in close(adj, [(i, 0)]) for i in forbidden for j in forbidden)
        assert (direct is None) == conflict
        blocked += conflict
    if compact:
        assert blocked == 8

    def output(h, rows, e):
        a, c = e
        n = len(h)-6
        J = [r >> 6 for r in h[6:]]
        core = attach(J, rows[a] >> 6, rows[c] >> 6)
        edge(core, n, n+1)
        U = (rows[a ^ 1] >> 6) | (1 << (n+1))
        V = (rows[c ^ 1] >> 6) | (1 << n)
        assert simple_tf(core) and independent(core, U) and independent(core, V)
        out = augment(attach(core, V), n+2, n+1, U)
        assert len(out) == len(h)+1 and simple_tf(out)
        assert all(out[i] & ((1 << n)-1) == J[i] for i in range(n))

    def row_masks(sign, chosen):
        return {w: (H[0][w] & H[1][w] & P) |
                mask(x for u, x in flags if u == w and chosen[u, x] == sign) for w in W}

    shared = {x for e in link for x in D[e]}
    key = {(w, x): (0 if x in shared else w, x) for w, x in flags}
    labels = [(key[i], key[j], k ^ int(i[0] in B)) for i, j, k in horiz]
    points = set(key.values())
    h = solve(points, labels)
    assert (h is None) == walk_conflict(points, labels)
    if h is not None:
        choice = {i: h[key[i]] ^ int(i[0] in B) for i in flags}
        assert valid(horiz, choice)
        for s in range(2):
            rows = row_masks(s, choice)
            assert all(not rows[a] & rows[c] for a, c in link)
            new = [r & ~mask(W) if j >= 6 else r for j, r in enumerate(H[s])]
            for w in W:
                new[w] = (new[w] & ~P) | rows[w]
                for x in vertices(rows[w]):
                    new[x] |= 1 << w
            assert simple_tf(new)
            output(H[s], rows, next(e for e in link if colour[e] != s))

    # Compare direct three-pair feasibility with its two-block compression.
    count = 0
    for e in link:
        s = 1-colour[e]
        base = [(i, j, int(k == s)) for i, j, k in horiz]
        base += [((u, x), (w, x), 1) for (u, w), k in colour.items()
                 if k == s for x in D[u, w]]
        old = {i: int(h0[i] == s) for i in flags}
        assert valid(base, old)
        a, c = e
        direct = solve(flags, base + [((a, x), (c, x), 1) for x in D[e]])
        adj = implications(flags, base)
        compressed = []
        for d, w in enumerate(e):
            for x in D[e]:
                forced = close(adj, [((w, x), 0)])
                compressed += [(x, y, d) for y in D[e] if x <= y and ((w, y), 1) in forced]
        alloc = solve(D[e], compressed)
        assert (direct is None) == (alloc is None) == walk_conflict(D[e], compressed)
        if alloc is None:
            continue
        forced = close(adj, [((e[d], x), 0) for x, d in alloc.items()])
        val = old | dict(forced)
        assert len(dict(forced)) == len(forced) and valid(base, val)
        assert all(not val[a, x] or not val[c, x] for x in D[e])
        rows = row_masks(s, {i: s if v else 1-s for i, v in val.items()})
        output(H[s], rows, e)
        count += 1
    return h is not None, count, blocked


def examples():
    for near in (False, True):
        for name, func, args, result in [
                ('demands', demand_case, (near, False), (True, 4)),
                ('protected', demand_case, (near, True), (True, 4)),
                ('pentagons', verify, (near, False), (False, 0)),
                ('open', verify, (near, True), (False, 0)),
                ('six', verify, (near, False, True), (False, 0))]:
            with redirect_stdout(StringIO()):
                host, H = func(*args)
            outcome = compatible(host, H, name == 'six')
            assert outcome[:2] == result
            print(name, 'near' if near else 'top', len(host), 'coherent, successful pairs, blocked directions (all edges)', *outcome)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    brute()
    five()
    six()
    examples()
