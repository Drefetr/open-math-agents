"""Local arithmetic and graph controls for ConditionalSurplus.md."""
from fractions import Fraction
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe

M = (0, 2, 5)


def module(k):
    v = set(range(k, k+6))
    g = set()
    for i in range(3):
        x, y, z = k+i, k+(i+1) % 3, k+i+3
        g.update([edge(x, y), edge(x, z), edge(y, z)])
    return v, g, frozenset(range(k+3, k+6))


def check(v, g, seed):
    choices = set(safe(v, g))
    c = max(map(len, choices))
    bad = conflicts(v, g)
    assert seed in choices and c-len(seed) <= 2
    pools = [p for p in choices if seed <= p]
    avail = {p: frozenset(x for x in v-p if p | {x} in choices) for p in pools}
    surplus = {p: len(avail[p])-M[c-len(p)] for p in pools}

    def pins(p):
        return {e for e in g if e <= avail[p] and
                (e in bad or any(e | {a} in bad for a in p))}

    def loss(p, i):
        w = avail[p]
        closed = i | {x for x in w-i if any(edge(x, y) in pins(p) for y in i)}
        tips = {x for x in w-i if any(frozenset({x, y, z}) in bad
                                       for y, z in combinations(i, 2))}
        assert avail[p | i] == w - closed - tips
        return len(closed | tips)

    for p in pools:
        w = avail[p]
        triples = {t for t in bad if len(t) == 3 and t <= w and
                   any(e <= t for e in pins(p))}
        for keep in powers(w):
            universal = all(p | t in choices for t in safe(
                keep, {e for e in g if e <= keep}))
            assert universal == (not any(t <= keep for t in triples))
            if universal:
                assert len(keep) <= M[c-len(p)]
        for i in powers(w):
            if p | i in choices:
                loss(p, i)

    if surplus[seed] <= 0:
        assert pins(seed) and not any(t <= avail[seed] for t in bad if len(t) == 3)
        print("Unsupported pin has no triple cost")
        return
    slope = Fraction(surplus[seed], 2*(c-len(seed)))
    p = max(pools, key=lambda s: (surplus[s]-slope*(c-len(s)), len(s)))
    r = c-len(p)
    assert p > seed and surplus[p] >= surplus[seed]/2
    for i in p:
        q = p-{i}
        for keep in powers(avail[p]):
            hit = any(t <= keep and len(t) == 3 and any(
                e <= t and any(e | {x} in bad for x in q) for e in g)
                      for t in bad)
            returns = all(q | s in choices for s in safe(
                keep, {e for e in g if e <= keep}))
            assert returns == (not hit)
            if returns:
                assert len(keep) <= M[r+1]
    for a in powers(p-seed):
        q = p-a
        gain = len(avail[q])-len(avail[p])
        for i in powers(avail[q]):
            if q | i not in choices:
                continue
            shift = len(i)-len(a)
            margin = loss(q, i)-gain-M[r]+M[r-shift]-slope*shift
            assert margin >= 0 and (shift <= 0 or margin > 0)
    print("Positive surplus, strict extension and all release exchanges passed")


if __name__ == "__main__":
    a, g, p = module(0)
    b, h, q = module(6)
    check(a | b, g | h, p | q)
    check({0, 1, 2}, {edge(0, 1), edge(1, 2), edge(0, 2)}, frozenset({0}))
