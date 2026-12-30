"""Targeted checks for BatchSwitches.md. Run with assertions enabled."""
from itertools import product
from fractions import Fraction
from cut_rewiring import edge, matching, powers, maxima, safe, rank


def is_matching(f):
    return len(set().union(*f)) == 2*len(f)


def paths(old, new):
    """Count augmenting components of the union of two matchings."""
    left = set(old ^ new)
    count = 0
    while left:
        comp = {left.pop()}
        while True:
            vertices = set().union(*comp)
            extra = {e for e in left if vertices.intersection(e)}
            if not extra:
                break
            comp.update(extra)
            left -= extra
        count += len(comp & new) > len(comp & old)
    return count


def check(a, b, inside, cap, f, plateau=False):
    grid = frozenset(product(a, b))

    def clash(e, g):
        i, j = e
        u, v = g
        return (i == u and edge(j, v) in inside) or (j == v and edge(i, u) in inside)

    def legal(cells):
        return not any(clash(x, y) for x, y in product(cells, repeat=2))

    def switch(batch):
        return frozenset(e for e in f if not any(clash(e, t) for t in batch)) | batch

    def restriction(cells, rect):
        x, y = rect
        return frozenset((i, j) for i, j in cells if i in x and j in y)

    assert legal(f)
    ma, mb = maxima(a, inside), maxima(b, inside)
    demand = {(x, y): len(x)+len(y)-cap for x, y in product(ma, mb) if len(x)+len(y) > cap}
    weight, cert = {}, {}
    for rect, r in demand.items():
        x, y = rect
        degree = lambda i: sum(i in e for e in inside)
        delta = sum(sorted(map(degree, s), reverse=True)[r-1] for s in rect)
        weight[rect] = Fraction(1, (len(x)-r+1)*(len(y)-r+1)+delta)
        cert[rect] = frozenset(list(matching(restriction(f, rect)))[:r])

    def phi(cells):
        return sum(weight[t]*max(0, r-len(matching(restriction(cells, t))))
                   for t, r in demand.items())

    initial = phi(f)
    if plateau:
        assert set(weight.values()) == {Fraction(1, 4)}
        assert sorted(map(len, cert.values())) == [1, 2, 2] and set(demand.values()) == {2}
        assert initial == Fraction(1, 4)
        assert all(phi(switch({z})) == initial for z in grid)
        k = frozenset({(0, 3), (1, 5)})
        assert switch(k) == k | f and phi(switch(k)) == 0
        last = (a, frozenset({3, 4, 5}))
        assert cert[last] == {(0, 5)} and paths(cert[last], k) == 1
        assert rank(a | b, inside | {edge(*e) for e in switch(k)}) == cap
    best, batches, doubles = initial, 0, 0
    for k in powers(grid):
        if not is_matching(k):
            continue
        out = switch(k)
        assert legal(out)
        batches += 1
        diff = initial-phi(out)
        best = min(best, initial-diff)
        lower = exact = 0
        for t, r in demand.items():
            m = cert[t]
            surviving = m & out
            lost = len(m-surviving)
            doubles += sum(sum(clash(e, z) for z in k) > 1 for e in m)
            new = restriction(k, t)
            p = paths(surviving, new)
            assert len(matching(surviving | new)) == len(surviving)+p
            lower += weight[t]*(min(p, r-len(surviving))-lost)
            full = matching(restriction(out, t))
            exact += weight[t]*(min(paths(surviving, full), r-len(surviving))-lost)
        assert lower <= exact == diff
    holes = charges = 0
    for target, r in demand.items():
        h = len(cert[target])
        if h == r:
            continue
        frozen = frozenset().union(*(m for t, m in cert.items() if t != target))
        x, y = target
        free = frozenset(e for e in product(x, y) if not any(clash(e, z) for z in frozen))
        k = matching(free)
        if len(k) > h:
            assert phi(switch(k)) < initial
        if best == initial:
            assert len(k) == h
            holes += 1
            assert any(len(u)+len(v) == cap+r-h and not restriction(free, (u, v))
                       for u, v in product(powers(x), powers(y)))
        # Check the rank step before applying any smaller-cap order comparison.
        d = max([0]+[demand[t]-len(cert[t]) for t in demand if t != target])
        for w in safe(a, inside):
            if not w:
                continue
            limit = cap+d-len(w)
            exceptional = [s for s in ma if w <= s] == [x]
            nbr = {j for i, j in frozen if i in w}
            keep = b - nbr
            large = [z for z in safe(b, inside) if z <= keep and len(z) > limit]
            assert all(exceptional and z <= y for z in large)
            if exceptional:
                keep = keep - set(sorted(y)[limit:])
            assert rank(keep, inside) <= limit
            charges += 1
    # Check the simultaneous discard construction of (5) on both shores.
    union = frozenset().union(*cert.values())
    for side, (shore, opposite) in enumerate(((ma, b), (mb, a))):
        for big in shore:
            for sub in powers(big):
                nbr = {e[1-side] for e in union if e[side] in sub}
                discard = set()
                for t in demand:
                    if t[side] != big:
                        continue
                    extra = sorted(t[1-side]-nbr)[cap-len(sub):]
                    assert len(extra) <= demand[t]-len(cert[t])
                    discard.update(extra)
                assert rank(opposite - nbr - discard, inside) <= cap-len(sub)

    return batches, doubles, holes, charges


if __name__ == "__main__":
    a, b = frozenset({0, 1}), frozenset({2, 3, 4, 5})
    tri = {edge(2, 3), edge(2, 4), edge(3, 4)}
    old = tri | {edge(0, 3), edge(0, 4), edge(0, 5), edge(1, 2), edge(1, 5)}
    assert rank(a | b, old) == 3
    assert not any(sum(e <= s for e in old) == 6 for s in powers(a | b) if len(s) == 4)
    results = [check(a, b, tri, 3, frozenset({(0, 5), (1, 2)}), True)]
    # A row confronting a bare pair cannot hit both singleton demands.
    results.append(check({0}, {1, 2}, {edge(1, 2)}, 1, frozenset({(0, 1)})))
    # Two new cells threaten the same old contact from opposite ends.
    results.append(check(a, {2, 3}, {edge(0, 1), edge(2, 3)}, 1, frozenset({(0, 2)})))
    totals = tuple(map(sum, zip(*results)))
    assert all(totals)
    print("plateau passed; batches, double threats, stalled demands, rank tests", totals)
