"""Matched contacts. Finite checks use a pentagon as a triangle-free template."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def nb(g, v):
    return {a for pair in g if v in pair for a in pair if a != v}


def check(marked):
    # Two blockers per anchor. One is in the core and one outside it.
    q = set(range(5))
    template = {edge(i, (i+1) % 5) for i in q}
    y, x, z = [0, 2], [5, 6], [7, 8]
    rows = {i: {9+i} for i in q}
    groups = [[{14}, {15}], [{16}, {17}]]
    if marked:
        groups[1] = [{16, 18}, {17, 19}]
    core = set.union(*rows.values()) | groups[0][0] | groups[1][0]
    base = core | groups[0][1] | groups[1][1]
    h = base | set(x)
    cap = len(base)
    g = set()
    for i, pair in enumerate(groups):
        for pts in pair:
            g.update(edge(x[i], t) for t in pts)
            g.update(edge(a, b) for a, b in combinations(pts, 2))
    old_bad = conflicts(h, g)
    old = safe(h, g)
    assert max(map(len, old)) == cap
    assert all(len(core-t) <= cap-len(t) for t in old if cap-len(t) < 2)
    f = g | template | {edge(i, w) for i in q for w in rows[i]}
    for i, j, k in zip(x, y, z):
        f.add(edge(i, j))
        f.update(edge(k, u) for u in nb(g, i) | nb(template, j))
    out = h | q | set(z)
    bad = conflicts(out, f)
    assert old_bad <= bad and template <= bad
    assert all(len(nb(f, i) & nb(f, j) & nb(f, k)) == 0
               for i, j, k in (t for t in bad if len(t) == 3))
    assert len(out) == len(h)+len(q)+len(z)
    cross = [a for a in bad if a-h and a & h]
    fresh = safe(q | set(z), {e for e in f if not e & h})
    states = set()
    best = 0
    for sites in fresh:
        tests = [c & h for c in cross if c-h <= sites]
        for orig in old:
            if any(u <= orig for u in tests):
                continue
            t, js = set(orig), sites & q
            actual = set(js)
            js = set(js)
            virtual = []
            for i in range(2):
                if z[i] in sites:
                    if x[i] in orig:
                        virtual.append(i)
                        js.add(y[i])
                    else:
                        t.add(x[i])
            states.add((len(t-orig), len(virtual)))
            assert len(t)+len(js) == len(orig)+len(sites)
            assert not any(c <= t for c in old_bad)
            assert not any(c <= js for c in template)
            assert all(not rows[v] & t for v in actual)
            assert all(groups[i][0]-t for i in virtual)
            assert len(core-t) >= len(js)
            best = max(best, len(orig)+len(sites))
    assert best == cap
    assert {(1, 1), (2, 0), (0, 2)} <= states
    return len(states)


def banks():
    # Maximise each bank directly for a fixed selection of the extra points.
    m, b = 5, 2
    k = m-1
    s = k+b
    cap = 4*s+2*b+4
    bank = set(range(cap))
    parts = [{2*i, 2*i+1} for i in range(s)]
    a = bank-set.union(*parts)
    c = bank-{2*i for i in range(k, s)}
    deleted = set(sorted(a)[:b])
    assert len(a) >= m and len(deleted) == b
    assert all(not a & p for p in parts)
    assert 4+s < cap-b
    for extras in powers(range(k, s)):
        available = bank-set().union(*(parts[i] for i in extras))
        d = cap-len(available)-len(extras)
        assert len(a-available) <= d and len(c-available) <= d
        assert cap-len(available-deleted)-len(extras) >= b
    assert m+b-k-b == 1 and m-k-2*b < 0


if __name__ == "__main__":
    banks()
    print("Decoded state counts, bare and marked:", check(False), check(True))
