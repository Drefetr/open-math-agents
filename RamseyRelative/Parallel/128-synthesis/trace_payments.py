from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from cut_rewiring import edge, powers, safe
from split_neighbourhoods import install


def supported(w, v, e):
    return w <= v and all(
        any(edge(x, z) in e and edge(y, z) in e for z in v)
        for x, y in combinations(w, 2) if edge(x, y) in e)


def check(v, e, rows, b):
    choices = safe(v, e)
    cap = max(map(len, choices))
    out, edges = install(v, e, rows, [0]*b+[1]*b,
                         product(range(b), range(b, 2*b)))
    hits = set()
    for s in choices:
        size = cap-len(s)+1
        if size > b:
            continue
        for i, row in enumerate(rows):
            if any(t <= row & s for t in e):
                continue
            if any(not any(edge(x, y) in e for y in row) for x in row & s):
                continue
            sites = range(len(v)+i*b, len(v)+(i+1)*b)
            hits.update(s.union(t) for t in combinations(sites, size))
    direct = {s for s in safe(out, edges) if len(s) == cap+1}
    assert hits == direct
    return out, edges, cap, hits


def tip_check():
    # Deleting the centre can leave a site as the only tip.
    v = set(range(5))
    e = {edge(0, i) for i in range(1, 5)} | {edge(1, 2), edge(2, 3), edge(3, 4)}
    lost = kept = 0
    for row in powers(v-{0}):
        out, edges, cap, hits = check(v, e, [row, v-{0}-row], 3)
        for z in out:
            rem = out-{z}
            actual = {s for s in safe(rem, {p for p in edges if p <= rem})
                      if len(s) == cap+1}
            assert actual == {w for w in hits if supported(w, rem, edges)}
            if z == 0:
                lost += sum(z not in w and w not in actual for w in hits)
                kept += sum(any(p <= w for p in e) for w in actual)
    assert lost and kept
    return lost, kept


def adaptive(b):
    v = set(range(2*b))
    leaves = v-{0}
    e = {edge(0, i) for i in leaves}
    common = None
    for long in combinations(leaves, b):
        for side in range(2):
            rows = [set(long), leaves-set(long)][::1-2*side]
            out, edges, cap, hits = check(v, e, rows, b)
            assert len(hits) == 1
            w, = hits
            assert w & v == set(long)
            common = w if common is None else common & w
            rem = out-{long[0]}
            assert max(map(len, safe(rem, {p for p in edges if p <= rem}))) == cap
    assert not common


def clusters(marked):
    leaves = set(range(1, 9))
    e = {edge(0, i) for i in leaves}
    blocks = [{i} for i in leaves]
    if marked:
        blocks = [{i, i+1} for i in range(1, 9, 2)]
        e.update(frozenset(t) for t in blocks)
    freq = Counter()
    for red in powers(leaves):
        for row in (red, leaves-red):
            freq[sum(t <= row for t in blocks)] += 1
    p = Fraction(1, 4 if marked else 2)
    for h in range(len(blocks)+1):
        assert Fraction(freq[h], 2**9) == comb(len(blocks), h)*p**h*(1-p)**(len(blocks)-h)
    # Two damaged contacts can destroy at most two complete blockers.
    for red in powers(leaves):
        if sum(t <= red for t in blocks) > 2:
            for lost in combinations(leaves, 2):
                assert any(t <= red-set(lost) for t in blocks)


if __name__ == "__main__":
    for marked in (False, True):
        clusters(marked)
    for b in (2, 3):
        adaptive(b)
    print("Cluster and adaptive controls passed. Tip losses and survivals:", tip_check())
