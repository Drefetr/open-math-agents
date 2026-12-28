"""Verify the anchored-shore criterion and the top/near demand constructions."""
from itertools import combinations, product
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from Alternating.example import R, B, g, guard, fixed, extra, link, mask, p, v
from Alternating.split import attach
from Folding.critical import augment, independent, profile
from glue import alpha, graph, simple_tf, vertices, edge


def check_repair(j, a, y, l, m, b, small):
    """Two sites receive a,y. The next five use the two completion rows."""
    n = len(j)
    core = attach(j, a, y)
    for row in (l, m):
        assert independent(j, row) and not row & (a | y)
    assert l != m
    if not l & ~m:
        l, m = m, l
    w = next(vertices(l & ~m))
    sites = 3 << n
    h = augment(attach(core, m | sites), n+2, w, l | sites)
    assert simple_tf(h) and len(h) == n+7
    assert all(h[i] & ((1 << n)-1) == j[i] for i in range(n))
    if small:
        assert alpha(core) == b
        assert alpha(h) <= b+1


def path(j, a, y, c, z, supplement, middle, b):
    n = len(j)
    h = attach(j, a, y, c, z, supplement, middle, 0)
    for i, k in ((0, 3), (1, 2), (4, 0), (4, 1), (4, 5), (5, 6), (6, 2), (6, 3)):
        edge(h, n+i, n+k)
    assert len(h) == n+7 and simple_tf(h) and alpha(h) <= b+1
    assert all(h[i] & ((1 << n)-1) == j[i] for i in range(n))


def scan(n):
    """Replay the abstract quadruples of Alternating/split.py."""
    edges = list(combinations(range(n), 2))
    full = (1 << n)-1
    tally = [0]*8
    paths = [0]*7
    for i in range(1 << len(edges)):
        h = graph(n, [edges[j] for j in vertices(i)])
        if not simple_tf(h):
            continue
        rank, sets = profile(h)
        b = rank[-1]
        if b < 3:
            continue
        tally[0] += 1
        tops = [s for s in sets if s.bit_count() == b]
        near = [s for s in sets if s.bit_count() == b-1]
        rows = [s for s in sets if all(s & m for m in tops)]
        subs = {x: [s for s in rows if s & x == s] for x in rows}
        good = {(x, y): [s for s in subs[x] if rank[full & ~(s | y)] <= b-2]
                for x, y in product(rows, repeat=2)}
        pairs = [(x, y) for x, y in good if good[x, y]]
        live = {(x, y): [s for s in rows if not s & (x | y)] for x, y in pairs}
        solved = set()
        for (a, y), (c, z) in product(pairs, repeat=2):
            if a & z or y & c:
                continue
            tally[1] += 1
            if any(rank[full & ~(x | u)] <= b-2 for x, u in ((a, c), (y, z))):
                continue
            if any(not l & r for l, r in product(good[a, y], good[c, z])):
                continue
            if any(not l & r for l, r in product(good[y, a], good[z, c])):
                continue
            tally[2] += 1
            # Equivalent to every directed demand having size b-1.
            clean = all(s in rows for s in [a & ~c, y & ~z, c & ~a, z & ~y])
            tally[3] += clean
            fixed_ok = max(len(live[a, y]), len(live[c, z])) >= 2
            tally[4] += fixed_ok
            flexible = [(l, r) for x, t in [(a, y), (c, z)]
                        for l, r in product(subs[x], subs[t]) if (l, r) in live]
            tally[5] += any(len(live[l, r]) >= 2 for l, r in flexible)
            if clean and not fixed_ok:
                assert c & ~a == z & ~y and a & ~c == y & ~z
                assert len(live[a, y]) == len(live[c, z]) == 1
                tally[6] += 1
            q = [s for s in near if not s & (a | c) or not s & (y | z)]
            guards = [s for s in sets if all(s & u for u in q)]
            for x, x1, d, d1 in ((a, y, c, z), (c, z, a, y)):
                l0, l1 = d & ~x, d1 & ~x1
                if l0 in rows and l0 == l1:
                    paths[0] += 1
                    assert all(not s & l0 for s in q)
                    paths[1] += bool(guards)
                    for guardrow in guards:
                        path(h, x, x1, d, d1, l0, guardrow & ~l0, b)
                        paths[2] += 1
                if len(live[x, x1]) != 1:
                    continue
                paths[3] += 1
                l, = live[x, x1]
                output = []
                for t in sets:
                    if t & ~l or not t:
                        continue
                    middle = 0
                    for j in vertices(t):
                        middle |= h[j]
                    if not independent(h, middle):
                        continue
                    assert all(bool(s & middle) == bool(t & ~s) for s in q)
                    if all(t & ~s for s in q):
                        output.append((t, middle))
                if output:
                    paths[4] += 1
                    paths[5] += (l0 != l1)
                    paths[6] += all(t.bit_count() > 1 for t, middle in output)
                    path(h, x, x1, d, d1, l, output[0][1], b)
            for x, y0 in flexible:
                if (x, y0) in solved:
                    continue
                solved.add((x, y0))
                for l, m in combinations(live[x, y0], 2):
                    check_repair(h, x, y0, l, m, b, True)
                    tally[7] += 1
    print('Order, anchored and path tallies', n, tally, paths)
    return tally


def two_point_path():
    """Both singletons fail. Their combined neighbourhood works."""
    h = graph(9, [(0, 2), (0, 3), (0, 5), (0, 8), (1, 3),
                  (1, 4), (4, 6), (6, 7), (7, 8)])
    a, y, c, z, l = map(mask, [[1, 5, 6], [2, 4, 7], [5, 8], [2, 3], [3, 8]])
    rank, sets = profile(h)
    b, full = rank[-1], (1 << len(h))-1
    rows = [s for s in sets if rank[full & ~s] < b]
    assert simple_tf(h) and b == 5 and all(s in rows for s in (a, y, c, z))
    assert not a & z and not y & c
    assert all(rank[full & ~(x | u)] <= b-2 for x, u in ((a, y), (c, z)))
    assert [s for s in rows if not s & (a | y)] == [l]
    assert not any(not s & (c | z) for s in rows)

    def good(x, u):
        return [s for s in rows if not s & ~x and rank[full & ~(s | u)] <= b-2]

    for x, u, d, e in ((a, y, c, z), (y, a, z, c)):
        assert all(s & t for s, t in product(good(x, u), good(d, e)))
    q = {s for s in sets if s.bit_count() == b-1
         and (not s & (a | c) or not s & (y | z))}
    assert q == {mask([2, 3, 4, 7]), mask([1, 5, 6, 8])}
    assert all(s & l for s in q) and independent(h, l)
    assert all(any(not h[t] & s for s in q) for t in vertices(l))
    middle = h[3] | h[8]
    assert middle == mask([0, 1, 7]) and all(s & middle for s in q)
    path(h, a, y, c, z, l, middle, b)
    print('Two-point path verified on nine exterior vertices')


def demand_case(near, protected):
    """Rebuild the four hosts of Alternating/Demands.md in the same label order."""
    bare = list(fixed) + list(extra)
    marked = [[(v, w) for w in shore] for shore in (R, B)]
    top = mask(guard)
    pairs, events, centres, yy, constraints = [], {}, {}, {w: [] for w in R+B}, {}
    n = 14

    def pair():
        nonlocal n, top
        pairs.append((n, n+1))
        bare.extend([(p, n), (n, n+1)])
        top |= 1 << n
        n += 2
        return n-1

    for a, c in link:
        colour = int(a-2 == c-4)
        marked[colour].append((a, c))
        centres[a, c] = x = pair()
        for w in (a, c):
            y = pair()
            yy[w].append(y)
            marked[1-colour].append((w, x))
            marked[colour].extend([(w, y), (x, y)])
            t = n
            n += 1
            events[t] = (w, x, y, 1-colour)
            bare.extend([(t, g(w)), (t, x-1), (t, y-1)])
            if near:
                bare.append((t, g(w ^ 1)))
    for t in events:
        for u in [p, 10, 11, 12, 13] + [i for i in events if i < t]:
            r = pair()
            if u != p:
                bare.append((r-1, u))
            bare.append((t, r))
            constraints[t, u] = (r-1, r)
    original = graph(n, bare + marked[0] + marked[1])
    traces = [(top, 0)]
    for a, c in link:
        switch = 10 + 2*(a-2) + c-4
        s = top ^ mask([g(a), g(c), switch])
        for (_, u), ends in constraints.items():
            if u == switch:
                s ^= mask(ends)
        traces.append((s, 0))
    for t, (w, x, y, sign) in events.items():
        s = top ^ mask([g(w), t, x-1, x, y-1, y])
        if near:
            s ^= 1 << g(w ^ 1)
        for (_, u), ends in constraints.items():
            if u == t:
                s ^= mask(ends)
        traces.append((s, sign))
    assert len(traces) == 13 and n == 182 and len(pairs) == 80
    if protected:
        shields = [pair() for _ in traces]
        for z, (s, sign) in zip(shields, traces):
            for q in vertices(s):
                (marked[sign] if original[q] & s else bare).append((q, z))
            bare.extend((z, other-1) for other in shields if z != other)
    host = graph(n, bare + marked[0] + marked[1])
    sides = [graph(n, bare + row) for row in marked]
    assert all(simple_tf(h) for h in sides)
    assert all(not host[x] & host[y] for x, y in bare)
    assert all(host[x] & host[y] for row in marked for x, y in row)
    assert all(independent(host, host[x] & host[y]) for x, y in bare+marked[0]+marked[1])
    b = 4 + len(pairs)
    assert b == top.bit_count()
    # Compressed exterior bound. Only the switches, guards and events need
    # branching. Each binary pair pays at most one, and a constraint with
    # both ends forbidden pays zero. The event left contacts force the
    # right y whenever that event's pair is full.
    for (t, u), (l, r) in constraints.items():
        assert (t, r) in bare and ((u, l) in bare or (l, u) in bare) and (l, r) in bare
    for t, (_, x, y, _) in events.items():
        assert (t, x-1) in bare and (t, y-1) in bare
    assert all((l, r) in bare for l, r in pairs)
    cases = mandatory = 0
    for prev in range(256):
        old = prev << 6
        if not independent(original, old):
            continue
        for flags in range(256):
            chosen = [t for j, t in enumerate(events) if flags >> j & 1]
            selected = old | mask(chosen)
            if not independent(original, selected):
                continue
            cases += 1
            debt = {l for (t, u), (l, r) in constraints.items()
                    if selected >> t & 1 and selected >> u & 1}
            bound = selected.bit_count() + len(pairs) - len(debt)
            assert bound <= b
            if bound != b:
                continue
            for w in R+B:
                if selected >> g(w) & 1:
                    continue
                assert not near and chosen and all(events[t][0] == w for t in chosen)
                assert all(events[t][2]-1 not in debt for t in chosen)
                mandatory += 1
    assert bool(mandatory) == (not near)
    for h in sides:
        assert independent(h, top)
        # Erase v,p,W from the indexing, then add all seven sites.
        exterior = [x >> 6 for x in h[6:]]
        for anchors, other in ((R, B), (B, R)):
            rows = [h[w] >> 6 for w in anchors]
            candidates = [mask([g(w)] if near else [g(w)] + yy[w]) >> 6 for w in other]
            check_repair(exterior, *rows, *candidates, b, False)
    print('Near, protected, order, cap, cases, missing-guard tests, constructions',
          near, protected, n, b+1, cases, mandatory, 4)
    return host, sides


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(3, 6):
        scan(n)
    two_point_path()
    for near, protected in product((False, True), repeat=2):
        demand_case(near, protected)
