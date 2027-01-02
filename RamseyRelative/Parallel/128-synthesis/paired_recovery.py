"""Finite verification of the mechanisms in PairedRecovery.md."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

from cut_rewiring import conflicts, edge, powers, safe


def allocation():
    # Two owners, two sites per owner. Their blocker lists share contacts.
    lists = [({0, 1}, {2}, {3, 4}), ({0}, {1, 3}, {4, 5})]
    points = range(6)
    sites = range(4)
    offers = [[i for i in sites if any(x in b for b in lists[i//2])]
              for x in points]
    for h in (0, 1):
        counts = {s: 0 for s in powers(sites)}
        for winners in product(*offers):
            failed = set()
            for i in sites:
                whole = sum(all(winners[x] == i for x in b)
                            for b in lists[i//2])
                if whole <= h:
                    failed.add(i)
            for sub in powers(failed):
                counts[sub] += 1
        for sub, count in counts.items():
            joint = Fraction(count, counts[frozenset()])
            bound = prod(Fraction(counts[frozenset({i})], counts[frozenset()])
                         for i in sub)
            assert joint <= bound


def flexible():
    # Check both routes for an omitted point: one new entrant or a pair.
    v = set(range(8))
    g = {edge(a, b) for a, b in [(0, 1), (1, 2), (2, 0), (1, 3),
                                   (2, 4), (5, 6), (6, 7)]}
    choices = safe(v, g)
    maximal = [t for t in choices if not any(t < u for u in choices)]
    bad = conflicts(v, g)
    counts = [0, 0]
    for base in maximal:
        for other in maximal:
            if len(other) != len(base):
                continue
            h = len(base-other)
            for x in base-other:
                reasons = [f for f in bad if x in f and f-{x} <= other]
                assert reasons
                for f in reasons:
                    new = f-base
                    assert 1 <= len(new) <= 2
                    counts[len(new)-1] += 1
                    if len(new) == 2:
                        forced = {w for w in base if new | {w} in bad}
                        assert x in forced and forced <= base-other and len(forced) <= h
                    else:
                        blocks = [c-new for c in bad if new < c and c-new <= base]
                        used = set()
                        for block in blocks:
                            if not used & block:
                                used |= block
                        assert len(used) <= 2*h
                        if x not in used:
                            w, = (f-new)-{x}
                            assert w in used & other
                            partners = {z for z in base if {z, w} in blocks}
                            assert x in partners and partners <= base-other
    assert min(counts) > 0
    return counts


def full_union():
    for width, count in [(2, 1), (4, 2)]:
        v = set(range(3*width))
        owners = set(range(count))
        g = {edge(a, b) for a, b in combinations(v, 2) if a//width != b//width}
        original = safe(v, g)
        cap = max(map(len, original))
        assert cap == 2*width
        assert set().union(*(t for t in original if len(t) == cap)) == v
        z = 3*width
        out = (v-owners) | set(range(z, z+2*count))
        core = {e for e in g if not e & owners}
        core.update(edge(z+i, z+i+1) for i in range(0, 2*count, 2))
        for skip in (0, 1):
            graph = core | {edge(z+i, j*width+i) for i in range(skip, 2*count)
                            for j in (1, 2)}
            assert max(map(len, safe(out, graph))) == cap+skip


def decode():
    # Hub 3 and its leaves, a forced owner 0, bare owner 1, triangle owner 2.
    v = set(range(12))
    owners = {0, 1, 2}
    g = {edge(3, i) for i in (0, 1, 2, 4, 5)}
    g.update(edge(1, i) for i in (6, 7))
    for a, b in [(8, 9), (10, 11)]:
        g.update([edge(a, b), edge(2, a), edge(2, b)])
    orig = safe(v, g)
    cap = max(map(len, orig))
    assert cap == 9
    maximal = [t for t in orig if not any(t < u for u in orig)]
    rows = [{3}, set(), {6}, {7}, {8, 9}, {10, 11}]
    sites = set(range(12, 18))
    template = {edge(12+i, 13+i) for i in (0, 2, 4)}
    out = (v-owners) | sites
    graph = {e for e in g if not e & owners} | template
    graph.update(edge(i, x) for i in sites for x in rows[i-12])
    bad = conflicts(out, graph)
    assert template <= bad
    assert {e for e in conflicts(v, g) if not e & owners} <= bad
    assert not any(all(edge(a, b) in graph for a, b in combinations(four, 2))
                   for four in combinations(out, 4))
    kinds = set()
    tested = 0
    best = 0
    for result in safe(out, graph):
        old, chosen = result-sites, result & sites
        best = max(best, len(result))
        assert old in orig
        assert len({(i-12)//2 for i in chosen}) == len(chosen)
        for ext in maximal:
            if not old <= ext or cap-len(ext) >= 3:
                continue
            tested += 1
            charges = set()
            missed = 0
            for i in chosen:
                x = (i-12)//2
                if x in ext:
                    paid = x
                    kinds.add("owner")
                else:
                    block = rows[i-12]
                    if not block or not block <= ext:
                        missed += 1
                        kinds.add('deficit')
                        continue
                    assert block | {i} in bad
                    paid = min(block-old)
                    kinds.add("pair" if len(block) == 2 else "bare")
                assert paid in ext-old and paid not in charges
                charges.add(paid)
            assert missed <= cap-len(ext)
            assert cap-len(old) >= len(chosen)
    assert kinds == {"owner", "pair", "bare", "deficit"}
    assert best == cap and len(out) == len(v)+len(owners)
    return tested


if __name__ == "__main__":
    allocation()
    full_union()
    print("Negative dependence passed. Omission branches:", flexible(),
          "Decodings:", decode())
