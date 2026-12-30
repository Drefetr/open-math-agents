"""Signed-link controls for Through.md. No first-failure model assumed."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def edges(paths):
    return [(a, b) for path in paths for a, b in zip(path, path[1:])]


def reachable(constraints, start):
    found = {start}
    while True:
        old = len(found)
        for a, b, s in constraints:
            if (a, s) in found:
                found.add((b, 1-s))
            if (b, s) in found:
                found.add((a, 1-s))
        if len(found) == old:
            return found


def test(name, paths):
    pairs = edges(paths)
    n = max(max(e) for e in pairs)+1
    # 0 and 1 are the two copies of the tested position.
    projected = {frozenset(0 if x == 1 else x for x in e) for e in pairs}
    assert all(len(e) == 2 for e in projected)
    assert not any(frozenset((a, b)) in projected and frozenset((a, c)) in projected
                   for a in range(n) for b, c in projected)
    counts = [0, 0, 0]
    # Store assignments as bits. Precompute which ones each constraint accepts.
    assignments = list(product(range(2), repeat=n))

    def mask(pred):
        return sum(1 << k for k, x in enumerate(assignments) if pred(x))

    allowed = {(a, b, s): mask(lambda x: not x[a] == x[b] == s)
               for a, b in pairs for s in (0, 1)}
    states = {(i, j): mask(lambda x: x[:2] == (i, j))
              for i, j in product(range(2), repeat=2)}
    for signs in product(range(2), repeat=len(pairs)):
        cs = [(a, b, s) for (a, b), s in zip(pairs, signs)]
        good = (1 << len(assignments))-1
        for e in cs:
            good &= allowed[e]
        assert good
        possible = {ij for ij, m in states.items() if m & good}
        for s in (0, 1):
            clash = any((j, 1-s) in reachable(cs, (i, s))
                        for i, j in product(range(2), repeat=2))
            assert clash == ((s, s) not in possible)
        if (0, 0) in possible or (1, 1) in possible:
            counts[0] += 1
            continue
        x, y = min(possible)
        if len(possible) == 1:
            counts[1] += 1
            for i, s in enumerate((x, y)):
                assert (i, s) in reachable(cs, (i, 1-s))
        else:
            counts[2] += 1
            assert (1, y) in reachable(cs, (0, x))
            assert (0, x) in reachable(cs, (1, y))
    print(name, "agree, forced, exchange", *counts)
    return counts


def terminals():
    # Terminal 0 is inserted last. The sign in each constraint is a centre.
    choices = [(i, j, c) for i in range(3) for j in range(i, 3) for c in (0, 1)]
    count = 0
    for bits in product(range(2), repeat=len(choices)):
        cs = [e for e, bit in zip(choices, bits) if bit]
        def feasible(skip):
            return any(all(not x[i] == x[j] == c for i, j, c in cs if i >= skip)
                       for x in product(range(2), repeat=3))
        if not feasible(1):
            continue
        forced = all((0, 1-c) in reachable(cs, (0, c)) for c in (0, 1))
        assert forced == (not feasible(0))
        count += forced
    print("three terminals, impossible insertions", count)


if __name__ == "__main__":
    assert test("pentagons", [[0, 2, 3, 4, 5, 0], [1, 6, 7, 8, 9, 1]])[1]
    assert test("paths", [[0, 3, 2], [0, 4, 2], [1, 5, 6, 2], [1, 7, 8, 2]])[2]
    terminals()
