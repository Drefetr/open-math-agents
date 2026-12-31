"""Small regression tests for FreePairs.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import edge, conflicts, powers
from simultaneous_arrivals import check_base, components, maximum_matching


def allowed(v, g, top, reserved, pending):
    bare = {e for e in conflicts(v, g) if len(e) == 2}
    nb = {x: {y for y in v if edge(x, y) in bare} for x in v}
    outside = v - reserved - top
    assert pending <= outside
    h = {edge(x,y) for x,y in product(top, outside) if edge(x,y) in g}
    h |= {edge(x,y) for x,y in combinations(outside-pending, 2)
          if not nb[x] & nb[y]}
    return h, nb


def verify_matching(v, g, w, y, m):
    assert 2*len(m) == len(v)-1 and set().union(*m) == v-{0}
    h, nb = allowed(v, g, w-{0}, {0}, y)
    assert m <= h
    assert all(e in g for e in m if e & w)
    assert all(any(x in e and e & w for e in m) for x in y)
    b = {edge(x,z) for x in v for z in nb[x]}
    assert not any(e <= w for e in b | m)
    assert not any(len(c) == 3 for c in conflicts(v, b | m))


def family(j):
    v, g, w = check_base()
    h, _ = allowed(v, g, w-{0}, {0}, set())
    m = set(maximum_matching(v-{0}, h))
    y = set()
    for i in range(j):
        a = 17 + 8*i
        v = v | set(range(a, a+8))
        g = g | {edge(a+x, a+(x+k)%8) for x in range(8) for k in (1,4)}
        g |= {edge(a+x,z) for x,z in product((3,6), (6,8))}
        w = w | {a, a+2, a+5}
        y |= {a+3, a+6}
        m |= {edge(a+x,a+z) for x,z in [(2,3), (5,6), (0,1)]}
        m.add(edge(a+4, 17+8*((i+1)%j)+7))
    assert not any(c <= w for c in conflicts(v, g-{edge(0,1)}))
    assert not any(c <= y for c in conflicts(v, g))
    if j == 1:
        h, _ = allowed(v, g, w-{0}, {0}, y)
        assert 2*len(maximum_matching(v-{0}, h)) < len(v)-1
        print("one block still fails")
    else:
        verify_matching(v, g, w, y, m)
        print(j, "blocks delivered on the original witness")


def barriers():
    # Check every maximal cut on the diameter-two block for all safe
    # request sets with this top, without invoking first-failure order.
    v = set(range(8))
    g = {edge(i,(i+k)%8) for i in v for k in (1,4)}
    t = {0,2,5}
    checked = 0
    for l in powers(v-t):
        if any(e <= l for e in g):
            continue
        h, nb = allowed(v, g, t, set(), l)
        if 2*len(maximum_matching(v, h)) == len(v):
            continue
        assert any(all(edge(x,y) in h for x,y in zip(sorted(t), ys))
                   and l <= set(ys) for ys in product(v-t, repeat=len(t))
                   if len(set(ys)) == len(t))
        cuts = [s for s in powers(v)
                if sum(len(q)%2 for q in components(v-s,h)) > len(s)]
        for s in cuts:
            if any(s < a for a in cuts):
                continue
            z = s | l
            groups = [q-t-l for q in components(v-s,h) if q-t-l]
            assert len(groups) >= 2
            assert set().union(*groups) == v-t-z
            for a,b in combinations(groups,2):
                assert all(nb[x] & nb[y] & z for x,y in product(a,b))
                assert len(a)*len(b) <= sum(len(nb[x]&a)*len(nb[x]&b) for x in z)
            assert v-t-z <= set().union(*(nb[x] for x in z))
            beta = max(map(len, nb.values()))
            assert sum(map(len, groups)) <= beta**2
            checked += 1
    assert checked
    print(checked, "maximal cuts satisfy the simultaneous cover")


if __name__ == "__main__":
    barriers()
    for count in (1, 2, 5):
        family(count)
