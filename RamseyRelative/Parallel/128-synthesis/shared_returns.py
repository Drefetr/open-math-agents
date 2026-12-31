"""Checks for SharedReturns.md. All conflicts are frozen in the full graph."""
from itertools import product
from adaptive_exchanges import control
from cut_rewiring import conflicts, edge, powers


def instance(q):
    s, t, g = set(), set(), set()
    x = set(range(12*(q+1), 12*(q+1)+q))
    base, _, local = control()
    covers = {}
    for j in range(q+1):
        offset = 12*j
        s.update(offset+i for i in base)
        t.update(range(offset+8, offset+12))
        g.update(edge(offset+i, offset+k) for i, k in local if 12 not in {i, k})
        for i, row in enumerate([(0, 2), (1, 3), (2,), (3,)]):
            covers[offset+8+i] = frozenset(offset+k for k in row)
    for j, v in enumerate(sorted(x), 1):
        g.update(edge(v, i+offset) for offset in (0, 12*j) for i in (0, 1, 10, 11))
    return s, t, x, g, covers


def check(q):
    s, t, x, g, covers = instance(q)
    bad = conflicts(s | t | x, g)
    assert not any(e <= s or e <= t or e <= x for e in bad)
    assert all(len(e & s) == 2 for e in bad if e & s and e-s)
    # Check the exact cap by disjoint pieces on actual original conflicts.
    for j in range(q+1):
        part = set(range(12*j, 12*j+12))
        if j:
            part.add(sorted(x)[j-1])
        internal = [e for e in bad if e <= part]
        assert max(len(u) for u in powers(part) if not any(e <= u for e in internal)) == 8
    for owner in t:
        assert all(e & covers[owner] for e in bad if owner in e and e & s)

    def image(y):
        return frozenset().union(*(covers[i] for i in y))

    tight = []
    for j in range(q+1):
        for y in powers(set(range(12*j+8, 12*j+12))):
            assert len(image(y)) >= len(y)
            if len(image(y)) == len(y):
                tight.append(y)
    for u, v in product(tight, repeat=2):
        assert image(u & v) == image(u) & image(v)
        assert len(image(u | v)) == len(u | v)
    roots = {}
    for i in s:
        choices = [y for y in tight if len(y) <= 2 and i in image(y)]
        if choices:
            roots[i] = frozenset.intersection(*choices)
            assert roots[i] in choices
    assert roots[0] == {8, 10}
    assert not any(4+12*j in roots for j in range(q+1))
    proposals = {}
    for v in x:
        starts = {i for i in s if edge(v, i) in g}
        proposals[v] = set().union(*(roots[i] for i in starts))
        assert edge(v, 10) in bad and edge(v, 0) in g and edge(0, 10) not in g
    for z in powers(x):
        w = set().union(*(proposals[v] for v in z))
        assert len(image(w)) <= len(w)
        records = [e for e in bad if e <= w | z and e & z]
        # All records in this control are singletons after projection.
        assert all(len(e & w) == 1 for e in records)
        bill = len(set().union(*(e & w for e in records)))
        assert 4*bill >= len(z)
        used = set(range(8, 12))
        chosen = []
        for e in records:
            if not e & used:
                chosen.append(e)
                used.update(e)
        assert len(chosen) == len(z)
    return len(tight)**2, 2**q


def mixed():
    # All subfamilies must pay again on their own proposals.
    proposals = [{0, 1}, {1, 2}, {0, 3}, {1, 3}]
    records = [(0, {0, 1}), (1, {1}), (2, {0, 3}), (3, {1, 3}), (1, {0, 2})]
    for z in powers(range(4)):
        w = set().union(*(proposals[v] for v in z))
        live = [(v, e) for v, e in records if v in z and e <= w]
        price = min(len(y) for y in powers(w) if all(y & e for _, e in live))
        assert 4*price >= len(z)
        for veto in powers(w):
            used, selected = set(veto), set()
            for v, e in live:
                if v not in selected and not e & used:
                    selected.add(v)
                    used.update(e)
            assert 9*len(selected) >= len(z)-4*len(veto)


if __name__ == '__main__':
    mixed()
    print("Tight-group pairs, independent subsets:", check(6))
