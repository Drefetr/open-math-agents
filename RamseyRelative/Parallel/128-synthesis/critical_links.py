"""Finite checks for CriticalLinks. Standard library only."""
from random import Random
from itertools import product
from record_splits import e, pairs, conflicts, safe, rank, subsets


def module():
    # Local paths are joined only by the two labels and the nonanchor.
    labels = {6, 7}
    tips = set(range(8, 12))
    leaves = set(range(12, 18))
    ext = set(range(6)) | tips | leaves
    g = {e(i, i+1) for i in range(5)}
    for i, j in enumerate((0, 1, 3, 4)):
        g.update([e(8+i, j), e(8+i, j+1), e(8+i, 12+i)])
    g.update([e(0, 16), e(5, 17)])
    assert rank(ext, conflicts(ext, g)) == 9
    full = leaves | {1, 2, 3, 4}
    witness = leaves | {1, 2, 4}
    results = {}
    for a, b in product((None, 2, 3), repeat=2):
        edges = g | {e(x, i) for x, drop in ((6, a), (7, b))
                     for i in range(6) if i != drop}
        bad = conflicts(ext | labels, edges)
        if a is None and b is None:
            assert safe(full, bad)
        if a == b == 2:
            assert safe(witness | labels, bad)
            assert e(2, 3) in bad and e(1, 2) not in bad
        scores = []
        for s in subsets(labels):
            reduced = {z-s for z in bad if z <= ext | s}
            scores.append(rank(ext, reduced))
        results[a, b] = scores
    assert results[None, None] == [10, 8, 8, 8]
    assert results[2, 2] == [9]*4
    assert results[2, 3][0] == 9 and results[2, 3][-1] == 8
    for d in (2, 3, 11, 151):
        for pattern in product((2, 3), repeat=2):
            # Nonanchor can be selected exactly in the no-label case.
            cap = max(d*a + max(1, len(s)) for a, s in
                      zip(results[pattern], subsets(labels)))
            assert cap == 9*d+1+int(pattern[0] == pattern[1])
    return len(results)


def test_matching():
    rng = Random(151)
    tested = 0
    for _ in range(250):
        v = set(range(8))
        # Random triangle-free link and a choice of protected edges.
        g = set()
        for edge in pairs(sorted(v)):
            if rng.random() > .4:
                continue
            x, y = edge
            if not any(e(x, z) in g and e(y, z) in g for z in v-edge):
                g.add(edge)
        f = {a for a in g if rng.random() < .5}
        s = g-f
        w = set().union(*s)
        fx = {a for a in f if a <= w}
        j = next(j for j in subsets(w) if all(j & a for a in fx))
        for u in subsets(v):
            if not safe(u, f):
                continue
            dx = {a for a in s if a <= u}
            if not dx or not all(a & j for a in dx):
                continue
            # Hall test on the entire selected part of the cover.
            for i in subsets(j & u):
                out = set().union(*(a-j for a in fx if a & i))
                assert out.isdisjoint(u) and len(out) >= len(i)
            used = set()
            for edge in dx:
                if used.isdisjoint(edge):
                    used.update(edge)
            tau = len(u)-rank(u, dx)
            assert len(used) >= tau and len(u & j) >= tau
            tested += 1
    assert tested
    return tested


def accounts():
    for r, t, l, extra in product(range(1, 10), range(10), range(2, 25), range(10)):
        q = max(1, 2*(r-1)+t+extra)
        eta = q-2*(r-1)-t
        assert 2*(q*(l-1)+1-t-(r-1)*l) >= (eta+1)*l
        b = (eta+4)//4
        B = l*(r-1)+r
        count = min(l, (B+r+3*b-1)//(r+3*b))
        assert (count-1)*(r+3*b) < B


if __name__ == "__main__":
    accounts()
    print("Module row tests and nonempty matching traces:", module(), test_matching())
