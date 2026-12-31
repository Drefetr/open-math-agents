"""Small local implication checks for TipConnectivity.md."""
from itertools import combinations
from random import Random
from cut_rewiring import conflicts, edge, powers


def induced(v, g):
    return {e for e in g if e <= v}


def check(v, g, a, b, z):
    def tips(e):
        return {w for w in v-e if all(edge(x, w) in g for x in e)}

    tip = {e: tips(e) for e in g}
    if any(e & a and e & b and not tip[e] for e in g):
        return (0, 0, 0)

    def selections(w):
        bad = conflicts(w, induced(w, g))
        return [s for s in powers(w) if not any(f <= s for f in bad)]

    bad = conflicts(v, g)

    def valid(s):
        return not any(f <= s for f in bad)

    sa, sb = selections(a), selections(b)
    nodes = {e for e in g if e <= a | b and tip[e] & a and tip[e] & b}
    internal = induced(a, nodes) | induced(b, nodes)
    assert (not internal) == all(valid(x | y) for x in sa for y in sb)
    cover = {max(e) for e in internal}
    assert a-cover and b-cover
    assert all(valid(x | y) for x in selections(a-cover) for y in selections(b-cover))
    if internal:
        return (1, 0, 0)
    restored = selections(b | {z})
    nbr = {x for x in a | b if edge(z, x) in g}
    for t in restored:
        if z in t:
            assert all(valid(t | x) for x in sa if not x & nbr)
    link = nbr & b
    d = {e for e in induced(link, g) if tip[e] & b}
    isolated = link - set().union(*induced(link, g))
    for row in powers(link):
        if not induced(row, g) and all(e & row for e in d):
            assert all(t | {z} in restored for t in sb if not t & (row | isolated))
    count = 0
    if len(a) == 2 and a in bad:
        for t in restored:
            if any(valid(t | {p}) for p in a):
                continue
            assert z not in t and not a & nbr
            blocks = [{e for e in induced(t, g) if p in tip[e] and tip[e] & (b | {z}) == {z}}
                      for p in a]
            assert all(blocks) and all(x.isdisjoint(y) for x in blocks[0] for y in blocks[1])
            count += 1
    return (1, 1, count)


def main():
    # Two selected edges become available only because of the unselected tip 6.
    v = frozenset(range(7))
    g = {edge(0, 1)}
    for p, i in [(0, 2), (1, 4)]:
        g.add(edge(i, i+1))
        g.update(edge(x, y) for x in (p, 6) for y in (i, i+1))
    a = frozenset([0, 1])
    assert check(v, g, a, v-a-{6}, 6) == (1, 1, 1)
    rng = Random(151)
    v = frozenset(range(8))
    counts = [0, 0, 0]
    for _ in range(2400):
        g = {edge(x, y) for x, y in combinations(v, 2) if rng.random() < .35}
        if any(len(induced(set(f), g)) == 6 for f in combinations(v, 4)):
            continue
        a = frozenset(range(rng.randrange(1, 5)))
        b = frozenset(range(len(a), rng.randrange(len(a)+1, 8)))
        counts = [x+y for x, y in zip(counts, check(v, g, a, b, 7))]
    assert counts[0] > counts[1] > 0
    print('covers, combination and restoration, double blockers:', counts, 'plus dedicated control')


if __name__ == '__main__':
    main()
