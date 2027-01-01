"""Checks for SupportedBlocks.md. No external packages."""
from itertools import combinations
from fractions import Fraction as F
from math import prod
from random import Random


def subsets(s):
    s = sorted(s)
    for j in range(len(s) + 1):
        for a in combinations(s, j):
            yield frozenset(a)


def pairs(s):
    return set(combinations(sorted(s), 2))


def tips(g, v, e):
    return frozenset(x for x in v-set(e) if pairs(set(e) | {x})-{e} <= g)


def safe(g, v, s):
    return s <= v and all(tips(g, v, e)-s and not tips(g, v, e) & s
                          for e in pairs(s) & g)


def pack(ws):
    used = set()
    packed = []
    for w in sorted(ws, key=len):
        if not used & w:
            packed.append(w)
            used.update(w)
    assert all(used & w for w in ws)
    return packed, used


def check_support(g, v, s):
    ws = [tips(g, v, e) for e in pairs(s) & g]
    packed, _ = pack(ws)
    delta = F(1, 4)
    actual = sum(delta**len(y)*(1-delta)**(len(v)-len(y))
                 for y in subsets(v) if safe(g, v-y, s))
    bound = (1-delta)**len(s)*prod(1-delta**len(w) for w in packed)
    assert actual <= bound
    h, p = 2, F(1, 3)
    small, used = pack([w for w in ws if len(w) <= h])
    assert len(used) <= h*len(small)
    cost = p*len(v)+len(pairs(s))*(1-p)**(h+1)
    for y in subsets(v-s):
        support = used | y
        for w in ws:
            if not w & support:
                support.add(min(w))
        if len(support) <= h*len(small) + cost:
            assert safe(g, s | support, s)
            return
    raise AssertionError("no support within budget")


def matchings(c):
    if not c:
        yield []
    else:
        i = min(c)
        for j in c-{i}:
            for rest in matchings(c-{i, j}):
                yield [(i, j)] + rest


def batches(g, v, x):
    a = {i for i in v-{x} if tuple(sorted((x, i))) in g}
    colours = []
    for i in sorted(a):
        for row in colours:
            if not pairs(row | {i}) & g:
                row.add(i)
                break
        else:
            colours.append({i})
    c = max(1, len(colours))
    wanted = {e for e in pairs(a)-g if tips(g, v, e) == {x}}
    if not wanted:
        return 0
    cases = []
    for left in subsets(a):
        batch = {e for e in wanted if len(set(e) & left) == 1
                 and any(set(e) <= row for row in colours)}
        cases.append((batch, F(1, 1 if c == 1 else 2)/2**len(a)))
    if c > 1:
        if c % 2:
            colours.append(set())
        choices = list(matchings(set(range(len(colours)))))
        for match in choices:
            batch = {e for e in wanted if any(set(e) & colours[i]
                     and set(e) & colours[j] for i, j in match)}
            cases.append((batch, F(1, 2*len(choices))))
    assert sum(p for _, p in cases) == 1
    for e in wanted:
        assert sum(p for b, p in cases if e in b) >= F(1, 2*c)
    for b, _ in cases:
        assert all(not tips(g | b, v-{x}, e) for e in b)
        assert all(tips(g | b, v-{x}, e) == tips(g, v-{x}, e)
                   for e in g if x not in e)
    return len(cases)


def test_random():
    rng = Random(151)
    v = frozenset(range(8))
    selections = laws = 0
    for _ in range(75):
        g = {e for e in sorted(pairs(v)) if rng.random() < .46}
        if any(pairs(t) <= g for t in combinations(v, 4)):
            continue
        for t in combinations(v, 4):
            s = frozenset(t)
            if safe(g, v, s):
                check_support(g, v, s)
                selections += 1
        laws += sum(batches(g, v, x) for x in v)
    print(selections, "support/thinning tests and", laws, "batch outcomes")


def test_packing():
    # Complete bipartite selections. Every internal edge has the
    # same bank of tips. Reserve an actual tip and never reuse it.
    for d in range(2, 12):
        a, b, c = (set(range(i*d, (i+1)*d)) for i in range(3))
        v = a | b | c
        g = pairs(v)-pairs(a)-pairs(b)-pairs(c)
        used = set()
        for i in range(d//2):
            s = frozenset({2*i, 2*i+1, d+2*i, d+2*i+1})
            assert safe(g, v-used, s) and not safe(g, s, s)
            _, support = pack([tips(g, v-used, e) for e in pairs(s) & g])
            block = s | {min(support)}
            assert not block & used and safe(g, block, s)
            used.update(block)
    print("Induced support packing passed")


def test_pressure():
    # Enumerate all deletion states on a fixed input. Choose a price
    # small enough that some changes are profitable. Check all
    # follow-ups that remain inside the finite optimization domain.
    v = frozenset(range(8))
    g = pairs(v)-pairs(range(3))-pairs(range(3, 6))-pairs(range(6, 8))
    def family(live):
        return {s for s in subsets(live) if len(s) == 3 and safe(g, live, s)}
    states = {v-y: family(v-y) for y in subsets(v) if len(y) <= 3}
    assert all(states.values())
    tests = 0
    for q in [F(11, 10), F(3, 2), F(2), F(4), F(8)]:
        h = min(states, key=lambda t: len(states[t])*q**len(v-t))
        for t in states:
            if t <= h:
                assert states[t] <= states[h]
                assert F(len(states[t]), len(states[h])) >= q**(-len(h-t))
                tests += 1
    print(tests, "uniform survival prices passed")


if __name__ == "__main__":
    test_random()
    test_packing()
    test_pressure()
