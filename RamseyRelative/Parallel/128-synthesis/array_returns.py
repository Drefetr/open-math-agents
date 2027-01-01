"""Small controls for array returns. All hosts are constructed directly."""
from itertools import combinations
from protected_payment import edge, host, safe, subsets
from spine_refunds import graph, attach


def neighbours(g, a):
    return set().union(*(e for e in g if a in e))-{a}


def check(p, wheels=False, both=False):
    ids = range(p)
    x, y, site = [[f"{a}{i}" for i in ids] for a in "xys"]
    g = set()
    cells = [(i, j) for i in ids for j in ids if i < j or (both and i != j)]
    for i, j in cells:
        w = f"w{i}{j}"
        g |= graph((x[i], y[j], w))
        if wheels:
            for a in (x[i], y[j]):
                ring = [w]+[w+a+str(l) for l in range(4)]
                for u, v in zip(ring, ring[1:]+ring[:1]):
                    g |= graph((a, u, v))
    vertices = set(x+y).union(*g)
    old = host(g)
    assert all(len(f) == 3 for f in old)
    cap = max(len(s) for s in subsets(vertices) if safe(old, s))
    if wheels:
        assert cap == len(vertices)-2*p+2
    base = g | {edge(x[i], y[i]) for i in ids}
    rows = {}
    for i in ids:
        a, b = [neighbours(g, u) for u in (x[i], y[i])]
        assert not a & b
        r = a | b
        assert safe(old, r)
        required = {f for f in g if f <= a or f <= b}
        omitted = r & set(y)
        while True:
            forced = set().union(*(f-omitted for f in required if f & omitted))
            more = set().union(*(neighbours(g, v) & r for v in forced))-omitted
            if not more:
                break
            omitted.update(more)
        assert any(f <= omitted for f in required) == (wheels and i < p-1)
        rows[site[i]] = r if wheels else r-omitted
    new = host(attach(base, rows))
    assert all(edge(x[i], y[i]) in new for i in ids)
    for s in subsets(vertices | set(site)):
        if safe(new, s):
            assert len(s) <= cap
            if not wheels:
                t = set(s)-set(site)
                for i in ids:
                    if site[i] in s:
                        t.add(x[i] if x[i] not in s else y[i])
                assert len(t) == len(s) and safe(old, t)
    if wheels or both:
        return
    full = {site[i]: neighbours(g, x[i]) | neighbours(g, y[i]) for i in ids}
    untrimmed = host(attach(base, full))
    excesses = 0
    for s in subsets(vertices | set(site)):
        if len(s) <= cap or not safe(untrimmed, s):
            continue
        excesses += 1
        selected = [i for i in ids if site[i] in s]
        empty = sum(x[i] not in s and y[i] not in s for i in selected)
        active = [(i, j) for i, j in combinations(selected, 2) if f"w{i}{j}" in s]
        nu = max(len(a) for a in subsets(active)
                 if len({i for i, j in a}) == len(a) == len({j for i, j in a}))
        assert nu >= empty+len(s)-cap
    assert excesses


if __name__ == "__main__":
    check(3)
    check(2, wheels=True)
    check(3, both=True)
    print("Array returns: omissions, double contacts, actual excess and odd wheels passed")
