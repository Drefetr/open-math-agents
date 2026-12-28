"""Certificate for Opposite.md. Python 3.10+, standard library."""
from pathlib import Path
import sys
from itertools import combinations

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Alternating.example import (p, v, R, B, W, g, guard, link, fixed, extra, graph,
                                 simple_tf, vertices, independent, mask)


def verify(near, opened, compact=False):
    bare = list(fixed) + list(extra)
    marks = [{tuple(sorted((w, v))) for w in shore} for shore in (R, B)]
    top = set(guard)
    mate = {}
    events = []
    forced = []
    n = 14

    def private():
        nonlocal n
        n += 2
        l, r = n-2, n-1
        mate[r] = l
        bare.extend([(p, l), (l, r)])
        top.add(l)
        return r

    def paint(h, x, y):
        marks[h].add(tuple(sorted((x, y))))

    def event(h, w, x, y):
        nonlocal n
        t = n
        n += 1
        events.append((t, h, w, x, y))
        bare.extend([(t, g(w)), (t, mate[x]), (t, mate[y])])
        if near:
            bare.append((t, g(w ^ 1)))

    def pentagon(h, w, x):
        # x already has colour h at w.
        ys = [private() for _ in range(4)]
        for y, k in zip(ys, [1-h, h, 1-h, 1-h]):
            paint(k, w, y)
        cycle = [x] + ys + [x]
        for j, (a, c) in enumerate(zip(cycle, cycle[1:])):
            paint(h if j % 2 else 1-h, a, c)
            if not j % 2:
                event(h, w, a, c)
        forced.append((h, w, x, ys))
        return ys

    centres = {}
    if compact:
        # Coupling §4. The two prescribed centres of each w are vertices
        # 0 and 1 of a pentagon with a duplicate of 0.
        assert not opened
        for a, c in link:
            h = int(a-2 != c-4)
            paint(1-h, a, c)
            centres[a, c] = (h, private())
            for w in (a, c):
                paint(h, w, centres[a, c][1])
        for w in W:
            sites = [x for h, x in sorted(centres[e] for e in link if w in e)]
            sites += [private() for _ in range(4)]
            for x, k in zip(sites[2:], (0, 0, 1, 0)):
                paint(k, w, x)
            for i, j, k in [(0,1,0),(1,2,0),(2,3,1),(3,4,0),(4,0,1),
                            (5,1,1),(5,4,0)]:
                paint(k, sites[i], sites[j])
                event(1-k, w, sites[i], sites[j])
    else:
        for a, c in link:
            h = int(a-2 != c-4)  # sign missing this pair, red = 0
            paint(1-h, a, c)
            x = private()
            centres[a, c] = (h, x)
            for w in (a, c):
                paint(h, w, x)
                if opened and (w, a, c) == (2, 2, 4):
                    z = private()
                    paint(1-h, w, z)
                    paint(1-h, x, z)
                    event(h, w, x, z)
                    paint(h, 5, z)
                    pentagon(h, 5, z)
                else:
                    ys = pentagon(h, w, x)
                    if (w, a, c) == (2, 2, 5):
                        alter = ys[2]

    controls = []
    for i in range(len(events)-1):
        r = private()
        controls.append(r)
        for j, (t, *_) in enumerate(events):
            bare.append((t, r if i == j else mate[r]))
    for u in [p, 10, 11, 12, 13]:
        r = private()
        controls.append(r)
        if u != p:
            bare.append((u, mate[r]))
        bare.extend((t, r) for t, *_ in events)

    bare = {tuple(sorted(e)) for e in bare}
    assert not (marks[0] & marks[1] or bare & (marks[0] | marks[1]))
    host = graph(n, bare | marks[0] | marks[1])
    H = [graph(n, bare | mark) for mark in marks]
    assert all(simple_tf(side) for side in H)
    assert all(not host[i] & host[j] for i, j in bare)
    assert all(host[i] & host[j] for i, j in marks[0] | marks[1])
    assert all(independent(host, host[i] & host[j]) for i, j in bare | marks[0] | marks[1])
    assert host[p] == mask(top | {v}) and host[v] == mask([p] + W)
    b, m = len(top), len(mate)
    assert b == 4 + m and all(independent(side, mask(top | {v})) for side in H)
    exterior = (1 << n) - (1 << 6)

    # The j-1 control losses hold for arbitrary j >= 1. Each selected
    # nonlast event has its own control. Every other event hits the other end.
    for i, (t, *_rest) in enumerate(events[:-1]):
        r = controls[i]
        assert host[r] >> t & 1
        assert all(host[mate[r]] >> u & 1 for u, *_ in events if u != t)
    for r, u in zip(controls[-5:], [p, 10, 11, 12, 13]):
        assert host[mate[r]] >> u & 1
        assert all(host[r] >> t & 1 for t, *_ in events)
    # Selecting any event forces the loss of a private pair if w occurs.
    for t, _, w, x, y in events:
        assert all(host[t] >> u & 1 for u in [g(w), mate[x], mate[y]])
        assert all(host[u] >> j & 1 for u, j in combinations([w, x, y], 2))
        if near:
            assert host[t] >> g(w ^ 1) & 1

    # Bound all choices with events by keeping one event and subtracting
    # the other event losses, without making any assumptions on their order.
    old = graph(14, fixed + extra)
    cases = 0
    for s in range(1 << 14):
        if not independent(old, s) or (s & 1 and s & mask(R) and s & mask(B)):
            continue
        for mode in [None] + events:
            cap = s.bit_count() + m
            if mode is not None:
                t, _, w, *_ = mode
                if host[t] & s:
                    continue
                cap += 1 - (s & mask([p, 10, 11, 12, 13])).bit_count() - (s >> w & 1)
            assert cap <= b+1
            if cap == b+1 and not s & 1:
                for side in H:
                    if independent(side, s):
                        assert s & mask(R) and s & mask(B)
            if near and not s & 63 and cap >= b:
                assert s == mask(guard) and mode is None
            cases += 1

    # Opposite witness traces. Any permitted row at w must hit {x,y}.
    for t, h, w, x, y in events:
        i = top - {g(w), mate[x], mate[y]} | {t, x, y}
        if near:
            i.remove(g(w ^ 1))
        for r in controls:
            if host[t] >> mate[r] & 1:
                i.remove(mate[r])
                i.add(r)
        s = mask(i)
        assert len(i) == b-int(near) and independent(H[h], s)
        assert not independent(H[1-h], s)
        assert host[w] & s == mask([x, y])
        if near:
            assert not host[w ^ 1] & s

    for (a, c), (h, x) in centres.items():
        # A near witness missing both original rows, including in the opened graph.
        d = 10 + 2*(a-2) + c-4
        i = top - {g(a), g(c)} | {d}
        for r in controls:
            if host[d] >> mate[r] & 1:
                i.remove(mate[r])
                i.add(r)
        assert len(i) == b-1 and all(independent(side, mask(i)) for side in H)
        assert not mask(i) & (host[a] | host[c])

    # The five local constraints force x in every case.
    for h, w, x, ys in forced:
        order = [x] + ys
        edges = [mask([order[j], order[(j+1) % 5]]) for j in [0, 2, 4]]
        choices = [mask(order[k] for k in vertices(u)) for u in range(32)]
        choices = [s for s in choices if independent(H[h], s) and all(e & s for e in edges)]
        assert choices and all(s >> x & 1 for s in choices)

    if opened:
        # At 2, changing its row to avoid 4 admits two solutions.
        h, x = centres[2, 4]
        k, opp = H[h], H[1-h]
        assert h == 0 and k[5] >> z & 1 and k[4] >> x & 1
        X = (k[2] & exterior & ~(1 << x)) | (1 << z)
        assert X >> alter & 1
        for row in [X, X ^ (1 << alter)]:
            assert row & (k[4] | ~host[2]) == 0 and row & k[5]
            assert independent(k, row)
            assert all(row >> y & 1 for y in vertices(host[2] & exterior)
                       if not host[2] & host[y])
            assert independent(opp, host[2] & exterior & ~row)
    print('Near, opened, order, cap, forced pentagons, witness traces, compressed cases',
          near, opened, n, b+1, len(forced), len(events), cases)
    return host, H


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for near in (False, True):
        for opened in (False, True):
            verify(near, opened)
