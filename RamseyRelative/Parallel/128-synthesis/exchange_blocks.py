"""Finite checks of ExchangeBlocks. Standard library only."""
from fractions import Fraction
from collections import Counter
from random import Random
from record_splits import conflicts, safe, rank, subsets, pairs, e
from recipient_swaps import blockers, extend

rng = Random(151)
stats = Counter()


def grid(a):
    # Odd cycle rows and columns. Two disjoint maximum colour classes
    # for the two layer graphs certified by residues of the coordinate sum.
    m = a*a
    def pt(i, j):
        return (i % a)*a + j % a
    def points(i):
        return tuple(range(4*i, 4*i+4))
    edges, expected, extra, exceptional = set(), set(), set(), set()
    for i in range(m):
        row, col = divmod(i, a)
        t, u, r, z = points(i)
        k = (row+col) % a
        if k < a-1:
            extra.add(t if k % 2 == 0 else u)
            exceptional.add(i)
        for tip in (r, z):
            expected.add(frozenset((t, u, tip)))
        for layer, j in enumerate((pt(row, col+1), pt(row+1, col))):
            for tip in (z, points(j)[3]):
                expected.add(frozenset((points(i)[layer], points(j)[layer], tip)))
    for tri in expected:
        edges.update(pairs(tri))
    v = frozenset(range(4*m))
    bad = conflicts(v, edges)
    assert expected == bad
    r = {x for x in v if x % 4 >= 2} | extra
    t = v-r
    assert safe(r, bad) and safe(t, bad) and len(r) == 2*m+a*(a-1)
    for _ in range(40):
        y = {x for x in t if rng.randrange(2)}
        drop = extra.copy()
        row = set()
        for i in range(m):
            ti, ui, ri, zi = points(i)
            if y & {ti, ui}:
                drop.add(zi)
            if {ti, ui} <= y:
                drop.add(ri)
            row.update(({ti, ui} & t) if i in exceptional or rng.randrange(2) else {ri, zi})
        assert len(drop) == len(y)+len(extra)
        assert safe(y | (r-drop), bad) and safe(row, bad) and len(row) == len(t)
        stats['grid rows'] += 1
    # Check the private and double triggers on the full source.
    full = t | extra
    for i in range(m):
        ti, ui, ri, zi = points(i)
        assert blockers(ri, full, bad) == [{ti, ui}]
        assert not frozenset.intersection(*blockers(zi, full, bad))
        assert safe(full-{ti, ui} | {ri, zi}, bad)


def trial(v, edges):
    bad = conflicts(v, edges)
    cap = rank(v, bad)
    r = rng.choice([x for x in subsets(v) if len(x) == cap and safe(x, bad)])
    t = extend(set(), v-r, bad)
    h = max([0]+[len(t-y)-len(extend(y, r, bad)) for y in subsets(t)])
    u = r
    while True:
        opts = [(a, b) for x in t for a in blockers(x, u, bad)
                for b in blockers(x, u, bad) if not a & b]
        if not opts:
            break
        a, b = rng.choice(opts)
        u = u-a-b
    names = {}
    for x in t:
        w = blockers(x, u, bad)
        if w:
            names[x] = rng.choice(sorted(frozenset.intersection(*w)))
    for width in (1, 2, 3):
        order = rng.sample(sorted(t), len(t))
        blocks = [frozenset(order[j:j+width]) for j in range(0, len(t), width)]
        trig = {}
        for z in u:
            w = blockers(z, t, bad)
            trig[z] = {b for b in blocks if (all(b & a for a in w) if w
                       else any(names.get(x) == z for x in b))}
        excess = sum(max(0, len(vals)-1) for vals in trig.values())
        stats['repetitions'] += excess
        mate = {}

        def augment(slot, seen):
            for z in u-seen:
                if slot not in trig[z]:
                    continue
                seen.add(z)
                if z not in mate or augment(mate[z], seen):
                    mate[z] = slot
                    return True
            return False

        for b in blocks:
            for _ in b:
                augment(b, set())
        f = h+len(r-u)+cap-len(t)
        for p in (Fraction(1, 9), Fraction(1, 20), Fraction(1, 100)):
            assert len(t)-len(mate) <= f/p+4*cap*p+(1-p)*excess
        # Check the stronger deterministic inequality before averaging.
        for selected in subsets(blocks):
            drop = frozenset().union(*selected)
            a = extend(t-drop, r, bad) & u
            missed = {z for z in a if not trig[z] & selected}
            uncharged = {z for z in missed if not blockers(z, t, bad)}
            assert safe(t | uncharged, bad)
            for z in missed-uncharged:
                w = blockers(z, t, bad)
                b = next(b for b in selected if b & w[0])
                w2 = next(pair for pair in w if not pair & b)
                assert any(k & w2 for k in selected-{b})
            stats['samples'] += 1
        assigned = {b: {z for z in mate if mate[z] == b} for b in blocks}
        live = {b for b in blocks if len(assigned[b]) == len(b)}
        arcs = {b: {mate[names[x]] for x in b if names.get(x) in mate} & (live-{b})
                for b in live}
        stats['arcs'] += sum(map(len, arcs.values()))
        for switched in subsets(live):
            if any(arcs[b] & switched for b in live-switched):
                continue
            row = set().union(*(assigned[b] if b in switched else b for b in live))
            assert safe(row, bad) and len(row) == sum(map(len, live))
            stats['legal rows'] += 1


if __name__ == '__main__':
    for size in (5, 7, 9):
        grid(size)
    v = frozenset(range(9))
    for _ in range(140):
        edges = set()
        for a in pairs(v):
            if rng.random() < .42 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        trial(v, edges)
    assert stats['repetitions'] and stats['arcs']
    print(dict(stats))
