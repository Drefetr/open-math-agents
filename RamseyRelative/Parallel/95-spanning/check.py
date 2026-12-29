"""Small regression checks for the paper. Only the Python standard library."""
from functools import lru_cache
from itertools import combinations, product


def subsets(s):
    for r in range(len(s) + 1):
        for a in combinations(sorted(s), r):
            yield frozenset(a)


def pairs(s):
    return frozenset(combinations(sorted(s), 2))


@lru_cache(None)
def triangles(e):
    return tuple(pairs(t) for t in combinations(sorted({x for a in e for x in a}), 3)
                 if pairs(t) <= e)


@lru_cache(None)
def safe(v, e):
    # Deliberately recompute on the given graph.
    bare = {a for a in e if not any(a in t for t in triangles(e))}
    return frozenset(u for u in subsets(v) if not (pairs(u) & bare)
                     and not any(t <= pairs(u) for t in triangles(e)))


def signed(n):
    v = frozenset(range(n))
    cases = minority = unsigned = 0
    for e in subsets(pairs(v)):
        if any(pairs(t) <= e for t in combinations(v, 4)):
            continue
        ts = triangles(e)
        if not ts:
            continue
        marks = sorted(set().union(*ts))
        # One original edge designated, and also every compatible pair.
        links = [j for j in subsets(marks) if 1 <= len(j) <= 2
                 and all(len(j & t) <= 1 for t in ts)]
        for colors in product((-1, 0, 1), repeat=len(marks)):
            pos = frozenset(a for a, c in zip(marks, colors) if c == 1)
            neg = frozenset(a for a, c in zip(marks, colors) if c == -1)
            if any(t & (pos | neg) and not (t & pos and t & neg) for t in ts):
                continue
            # n=4 tests all domains. n=5 uses the full graph.
            for live in (subsets(v) if n == 4 else [v]):
                kept = (e - pos) & pairs(live)
                for j in links:
                    restored = frozenset(a for a in pos & j & pairs(live)
                                         if not any(a in t and t - {a} <= kept for t in ts))
                    out = kept | restored
                    assert triangles(out) == triangles(kept)
                    assert safe(live, out) <= safe(v, e)
                    cases += 1
                    # A selectable pair is absent or has a common neighbour.
                    for a in j & pairs(live):
                        if frozenset(a) not in safe(live, out):
                            continue
                        witnesses = [t for t in ts if a in t and t - {a} <= kept]
                        assert witnesses
                        if a in pos:
                            assert all(t & neg for t in witnesses)
                            if len(pos | neg) == len(marks):
                                assert all(t - {a} <= neg for t in witnesses)
                                minority += 1
                        else:
                            assert all(not (t & (pos | neg)) for t in witnesses)
                            unsigned += 1
    print("signed", n, cases, "full minority pairs", minority, "unsigned pairs", unsigned)


def returns(n):
    v = frozenset(range(n))
    count = move = 0
    for e in subsets(pairs(v)):
        if any(pairs(t) <= e for t in combinations(v, 4)):
            continue
        ts = triangles(e)
        cap = max(map(len, safe(v, e)))
        marked = frozenset().union(*ts)
        bare = e - marked
        for edge in marked:
            ends = frozenset(edge)
            z = frozenset(a for a in v - ends if pairs(ends | {a}) <= e)
            b = frozenset(a for a in v - ends if pairs(ends | {a}) & bare)
            records = [z & w for w in subsets(v) if len(w) == cap + 1 and ends <= w
                       and not pairs(w) & bare
                       and all(edge in t or not t <= pairs(w) for t in ts)]
            for h in subsets(z):
                if any(not w & h for w in records):
                    continue
                t = v - ends - b - h
                j = frozenset(a for a in e & pairs(t) if
                              any(pairs(set(a) | {s}) <= e for s in ends)
                              and sum(a in tri for tri in ts) > 1)
                for f in subsets(t):
                    r = t - f
                    if j & pairs(r):
                        continue
                    assert max(map(len, safe(r, e & pairs(r)))) <= cap - 2
                    count += 1
                    for a in subsets(f):
                        if not a:
                            continue
                        u = r | a
                        # Strip the P edges even when all supports lie in X.
                        for p in safe(r, e & pairs(r)):
                            x = {d for d in u - p if len((pairs(p | {d}) - pairs(p)) & e) >= 2}
                            if x & a:
                                continue
                            live = u - x
                            k = (e & pairs(live)) - pairs(p)
                            for w in safe(live, k):
                                assert w in safe(u, e & pairs(u))
                                if len(w) == cap - 1:
                                    assert j & pairs(w) and a & w
                                    if len(a) == 1:
                                        assert w - a in safe(r, e & pairs(r))
                                    move += 1
    print("returns", n, count, "restored selections", move)


def split_sites():
    # For each used group subset check the actual independence number
    # by enumerating the possible copies, then the pentagon separately.
    for t in range(1, 8):
        copies = set(range(2*t))
        cycle = frozenset(range(5))
        ce = frozenset({(0, 4)} | {(i, i+1) for i in range(4)})
        forbidden = [{0, 2}, {1, 3}]
        edges = {(i, t+j) for i in range(t) for j in range(t) if i != j}
        for w in subsets(copies):
            if pairs(w) & edges:
                continue
            avail = cycle - set().union(*(forbidden[i // t] for i in w))
            k = len({i % t for i in w})
            assert len(w) + max(map(len, safe(avail, ce & pairs(avail)))) <= k + 2
    print("split pentagon profiles 1..7 OK")



def seven():
    # A nonempty lift vanishes on deleting a shared contact.
    v = frozenset(range(7))
    e = pairs([0, 1, 2]) | pairs([0, 3, 4]) | pairs([3, 4, 5]) | {(2, 6), (5, 6)}
    r = v - {0, 1, 2, 3}
    p = frozenset({4, 6})
    assert max(map(len, safe(v, e))) == 4
    assert p in safe(r, e & pairs(r))
    assert {a for a in r - p if pairs(p | {a}) - pairs(p) <= e} == {5}
    for s, expected in [(r | {3}, {frozenset({3, 4, 6})}), ((r | {3}) - {5}, set())]:
        assert {w for w in safe(s, e & pairs(s)) if len(w) == 3} == expected
    print("seven-point lift lost its sole support OK")


def mixed(n):
    # The two ends are external. Choose their neighbourhoods by type.
    v = frozenset(range(n))
    count = both = crossing = 0
    for e in subsets(pairs(v)):
        ts = triangles(e)
        if not ts or any(pairs(t) <= e for t in combinations(v, 4)):
            continue
        sides = [x for x in subsets(v) if not any(t <= pairs(x) for t in ts)]
        marks = frozenset().union(*ts)
        for i in sides:
            for j in sides:
                if e & pairs(i & j):
                    continue
                for a in subsets(i):
                    if not a & j:
                        continue
                    r = v - a
                    links = (pairs(i) | pairs(j)) & marks
                    if links & pairs(r):
                        continue
                    ext = set()
                    cross = set()
                    for t in ts:
                        if t <= pairs(r):
                            continue
                        for uv in t & pairs(r):
                            if not (set(uv) & i):
                                ext.add(uv)
                            if len(t & links) == 2 and not t & pairs(a) and t & pairs(i) and t & pairs(j):
                                cross.add(uv)
                    if any(t & (ext | cross) for t in triangles(e & pairs(r))):
                        continue
                    out = e - cross - {uv for uv in marks - links
                                       if set(uv) & a and not set(uv) <= i}
                    assert safe(v, out) <= safe(v, e)
                    assert links <= out
                    assert not any(t & links for t in triangles(out))
                    count += 1
                    both += bool(pairs(a) & e)
                    crossing += bool(cross)
    print("mixed", n, count, "with adjacent labels", both, "crossing", crossing)


def side(n):
    # Here side is the neighbourhood of an external centre. Check the
    # simultaneous edit directly, without interpreting any signs.
    v = frozenset(range(n))
    count = adjacent = 0
    for e in subsets(pairs(v)):
        ts = triangles(e)
        if not ts or any(pairs(t) <= e for t in combinations(v, 4)):
            continue
        for side in subsets(v):
            if any(t <= pairs(side) for t in ts):
                continue
            for a in subsets(side):
                if not a:
                    continue
                r = v - a
                old = e & pairs(r)
                ext = {uv for uv in old & pairs(r - side)
                       if any(pairs(set(uv) | {d}) <= e for d in a)}
                if any(t & ext for t in triangles(old)):
                    continue
                out = frozenset(uv for uv in e if set(uv) <= r or set(uv) <= side
                                or not any(uv in t for t in ts))
                assert safe(v, out) <= safe(v, e)
                links = (e & pairs(side)) - pairs(r)
                assert not any(t & links for t in triangles(out))
                count += 1
                adjacent += bool(pairs(a) & e)
    print("side", n, count, "with adjacent labels", adjacent)


def tips():
    # Fix edge 01 by labelling. For uniform and mixed assignments
    # test even the local implication on small selections of any size.
    v = frozenset(range(6))
    cases = novel = exterior = 0
    for extra in subsets(pairs(v) - {(0, 1)}):
        e = extra | {(0, 1)}
        if any(pairs(t) <= e for t in combinations(v, 4)):
            continue
        z = sorted(a for a in v - {0, 1} if {(0, a), (1, a)} <= e)
        if not z:
            continue
        base = e - {(0, 1)}
        for directions in product((-1, 0, 1), repeat=len(z)):
            chosen = {a: i for a, i in zip(z, directions) if i >= 0}
            if not chosen:
                continue
            lost = {tuple(sorted((a, u))) for a, i in chosen.items()
                    for u in v - {0, 1, a} if pairs({a, u, i}) <= e}
            g = base - lost
            cases += 1
            live = frozenset().union(*triangles(g))
            assert all((i, a) not in live for a, i in chosen.items())
            # A new set beyond both old families uses a charged tip.
            for w in safe(v, g) - safe(v, base) - safe(v, e):
                assert set(chosen) & w and not {0, 1} <= w
                novel += 1
                for t in triangles(e):
                    if not t <= pairs(w):
                        continue
                    assert len(t & lost) == 1 and t - lost <= live
                    a, u = next(iter(t & lost))
                    if u in z:
                        a, u = u, a
                    b, = set().union(*t) - {a, u}
                    assert b not in {0, 1} and (chosen[a], b) not in e
                    if len(chosen) == len(z) and len(set(directions)) == 1:
                        assert any(pairs({u, b, c}) <= g for c in v - set(z) - {0, 1, u, b})
                        exterior += 1
    assert exterior > 0
    print("tips", cases, "new sets", novel, "uniform exterior", exterior)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    signed(4)
    signed(5)
    returns(5)
    seven()
    side(5)
    mixed(4)
    split_sites()
    tips()
