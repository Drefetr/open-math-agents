"""Finite controls for 88. No dependencies, data files or search premises."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("run without -O")


def subsets(s, k):
    return list(map(frozenset, combinations(s, k)))


def six():
    # First method. Edge masks, all triples and all four-sets.
    v = frozenset(range(6))
    pairs = subsets(v, 2)

    def bits(s):
        return sum(1 << i for i, e in enumerate(pairs) if e <= s)

    three = [(bits(t), bits(v - t)) for t in subsets(v, 3)]
    four = [bits(t) for t in subsets(v, 4)]
    result = {}
    for g in range(1 << 15):
        if any(g & t == t for t, _ in three):
            continue
        if any(not (g & a or g & b) for a, b in three):
            continue
        n = sum((g & s).bit_count() >= 2 for s in four)
        deg = [sum(bool(g & (1 << i)) for i, e in enumerate(pairs)
                   if x in e) for x in v]
        assert n >= 10
        result[g] = n, max(deg)

    # Second method. Grow triangle-free graphs by independent rows.
    # Test balance by colouring connected components in both directions.
    other = {}

    def grow(adj):
        k = len(adj)
        if k < 6:
            for j in range(k + 1):
                for row in subsets(range(k), j):
                    if all(adj[x].isdisjoint(row) for x in row):
                        grow([a | {k} if i in row else a
                              for i, a in enumerate(adj)] + [row])
            return
        sizes, colour = {0}, {}
        for x in range(6):
            if x in colour:
                continue
            stack, count = [x], [0, 0]
            colour[x] = 0
            while stack:
                y = stack.pop()
                count[colour[y]] += 1
                for z in adj[y]:
                    if z not in colour:
                        colour[z] = 1 - colour[y]
                        stack.append(z)
                    elif colour[z] == colour[y]:
                        sizes.clear()
            sizes = {a + b for a in sizes for b in count}
        if 3 in sizes:
            return
        d = [len(a) for a in adj]
        m = sum(d) // 2
        n = sum(m - d[x] - d[y] + (y in adj[x]) >= 2
                for x, y in combinations(range(6), 2))
        if max(d) <= 2:
            assert sorted(d) == [0, 2, 2, 2, 2, 2]
        code = sum(1 << pairs.index(frozenset((x, y)))
                   for x in range(6) for y in adj[x] if x < y)
        other[code] = n, max(d)

    grow([])
    assert result == other
    print("six labels", len(result), "four-set counts",
          sorted(Counter(n for n, _ in result.values()).items()))


def cycle():
    # At one centre place the two disjoint adjacent-edge tip sets
    # in every independent position on the five-cycle. Check deletion
    # by bipartition directly, then compare with the common-neighbour rule.
    v = frozenset(range(5))
    edges = {frozenset((i, (i + 1) % 5)) for i in v}
    options = subsets(v, 1) + [p for p in subsets(v, 2) if p not in edges]
    states = set()
    tests = 0
    for a, b in product(options, repeat=2):
        if a & b:
            continue
        g = edges | {frozenset((i, 5)) for i in a} | {
            frozenset((j, 6)) for j in b}
        counts = []
        for s, opposite in ((a, b), (b, a)):
            count = 0
            for x in s:
                tests += 1
                live = [tuple(e) for e in g if x not in e]
                bip = any(all(c[i] != c[j] for i, j in live)
                          for c in product((0, 1), repeat=7))
                mid = opposite == {(x-1) % 5, (x+1) % 5}
                assert mid == (not bip)
                count += mid
            counts.append(count)
        states.add((len(a), len(b), *counts))
    # Allow even inconsistent tip identities, asking only for enough
    # ends per edge. Compare against direct enumeration of size strings.
    good = set()
    for seq in product(states, repeat=5):
        if all(a[1] == b[0] and a[3] + b[2] >= a[1]
               for a, b in zip(seq, seq[1:] + seq[:1])):
            good.add(tuple(a[1] for a in seq))
    sizes = {s for s in product((1, 2), repeat=5)
             if all(s[i] <= (s[i-1] == 2) + (s[(i+1) % 5] == 2)
                    for i in range(5))}
    assert sizes == good == {(2,) * 5}
    print("tip deletions", tests, "surviving sizes", sorted(good))


def scores():
    # Direct maxima over the bounds in Four.md, separate from Lean.
    curves = {8: [19, 12, 11, 12], 9: [8, 6, 6], 10: [3, 3], 11: [0]}
    old = {8: [8, 6, 4], 9: [3, 2], 10: [0]}
    maxima = {}
    for kind, bonus in (("ordinary", 0), ("T", 4), ("R", 12)):
        for d in range(8, 12):
            for h in range(8, d + 1):
                for b in range(d - h + 1):
                    if kind == "R":
                        l = curves[h][b]
                    else:
                        j = b - (kind == "T")
                        if not 0 <= j < len(old.get(h, [])):
                            continue
                        l = 1 + old[h][j]
                    score = 2 + h * (d - 2 + b) + 2*l + 3*(h - 8)
                    assert score <= 92 + bonus + 18*(d == 11)
                    key = kind, d == 11
                    maxima[key] = max(maxima.get(key, 0), score)
    print("scores", sorted(maxima.items()))


if __name__ == "__main__":
    six()
    cycle()
    scores()
