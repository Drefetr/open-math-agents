"""Regression checks for PivotBalance.md. No graph library required."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers


def control(a, b, extra=False):
    x, y, d, w = 0, 1, 2, 3
    m = a+b
    left, right = set(range(4, 4+a)), set(range(4+a, 4+m))
    p, q = min(left), min(right)
    e = {edge(x, y), edge(x, d), edge(y, d), edge(d, p), edge(d, q),
         edge(w, x), edge(w, p+m), edge(w, q+m)}
    for side, owner in ((left, x), (right, y)):
        for z in side:
            e.update([edge(z, owner), edge(z, z+m)])
            if z > min(side):
                e.add(edge(z-1, z))
        if len(side) >= 5 and len(side) % 2:
            e.add(edge(min(side), max(side)))
    if extra:
        # Outside tip of an otherwise clean cross edge.
        l, r = max(left), max(right)
        e.update([edge(l, r), edge(l, 4+2*m), edge(r, 4+2*m)])
    v = set(range(4+2*m+int(extra)))
    return v, e, [left, right, {w}]


def stats(v, e):
    bad = conflicts(v, e)
    marked = e-bad
    deg = [sum(k in p for p in marked) for k in range(len(v))]
    return (len(marked), sum(len(t) == 3 for t in bad), deg)


def switched(e, moved):
    return {edge(1-owner, z) if z in moved and owner < 2 else p
            for p in e for owner, z in [sorted(p)]}


def safe_set(t, bad):
    return not any(p <= t for p in bad)


def cap_ok(exterior, bad, cap):
    return all(not safe_set(t | s, bad) for s in ({0}, {1}, {0, 1})
               for t in exterior[cap+1-len(s)])


def check(a, b):
    v, e, parts = control(a, b)
    cap = a+b+2
    w = v-{0, 1}
    base = conflicts(v, e)
    old = stats(v, e)
    # A full exterior has at most one from each point-leaf pair plus 2.
    exterior = {j: [frozenset(t) for t in combinations(w, j) if safe_set(set(t), base)]
                for j in [cap-1, cap]}
    assert exterior[cap] and cap_ok(exterior, base, cap)
    assert not cap_ok(exterior, conflicts(v, e-{edge(0, 1)}), cap)
    items = [(p-{j}, j) for p in base for j in (0, 1) if j in p and 1-j not in p]
    traces = [t for t in exterior[cap-1] if all(not s <= t for s, _ in items)]
    assert traces and all(2 in t for t in traces)
    passed = 0
    for bits in powers(range(3)):
        moved = set().union(*(parts[k] for k in bits))
        new = switched(e, moved)
        bad = conflicts(v, new)
        assert {p for p in bad if p <= w} == {p for p in base if p <= w}
        m, tri, deg = stats(v, new)
        assert (m, tri) == old[:2] and deg[2:] == old[2][2:]
        transfer = len(moved & parts[0])-len(moved & parts[1])
        assert deg[:2] == [old[2][0]-transfer, old[2][1]+transfer]
        def owners(t):
            return {j ^ int(bool(s & moved)) for s, j in items if s <= t}
        keep = all(len(owners(t)) == 2 for t in exterior[cap])
        assert keep == cap_ok(exterior, bad, cap)
        if keep:
            split = (0 in bits) == (1 in bits)
            erased = new-{edge(0, 1)}
            assert cap_ok(exterior, conflicts(v, erased), cap) == (not split)
            passed += not split
    assert passed
    print('Sides', a, b, 'exterior maxima', len(exterior[cap]), 'successful flips', passed)


def extra_triangle():
    v, e, parts = control(2, 2, True)
    new = switched(e, parts[0])
    assert not any(all(edge(x, y) in new for x, y in combinations(q, 2))
                   for q in combinations(v, 4))
    before, after = stats(v, e), stats(v, new)
    assert after[0] == before[0] and after[1] == before[1]+1
    print('Clean crossing adds one triangle at unchanged marks')


def changing_witness():
    # Endpoints 0,1. Tips 2,3. Exclusive edges 45,67. Leaves 8..11.
    v = set(range(14))
    e = {edge(0, 1), edge(4, 5), edge(6, 7), edge(12, 13)}
    e |= {edge(a, b) for a in (0, 1) for b in (2, 3)}
    e |= {edge(0, x) for x in (4, 5, 6)} | {edge(1, 7)}
    e |= {edge(x, x+4) for x in range(4, 8)}
    for j in (0, 1):
        e |= {edge(2+j, x+j) for x in (4, 6, 12)}
    for flips in powers((0, 1)):
        moved = {4+2*j+k for j in flips for k in (0, 1)}
        new = switched(e, moved)
        before = conflicts(v, new)
        after = conflicts(v, new-{edge(0, 1)})
        assert not any(safe_set(set(t), before) for t in combinations(v, 8))
        for j in (0, 1):
            t = {0, 1, 2+j, 13-j, 8, 9, 10, 11}
            assert safe_set(t, after) == (j == 1-len(flips) % 2)
    print('Two-tip witness reversal passed')


if __name__ == '__main__':
    check(2, 2)
    check(3, 2)
    check(5, 2)
    extra_triangle()
    changing_witness()
