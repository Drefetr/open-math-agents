"""Local checks of AdaptiveComparisons.md. All witnesses are original."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers, rank


def example():
    # Each outside point z tips two base edges. The two prescribed sets
    # keep different edges at that z. Private triangles certify exact cap.
    graph, base, owners, rows = set(), set(), set(), {}
    witnesses, first = {}, {}
    for i in range(2):
        x = ('owner', i)
        owners.add(x)
        a, b = ('a', i), ('b', i)
        graph.update([edge(a, b), edge(x, a), edge(x, b)])
        base.update([a, b])
        first[x] = []
        for j in range(4):
            pts = [('z', i, j, k) for k in range(1+j%2)]
            first[x].append(frozenset(pts))
            if len(pts) == 2:
                graph.add(edge(*pts))
            for z in pts:
                graph.add(edge(x, z))
                v, w, u = [('v', z, k) for k in range(3)]
                graph.update([edge(v, w), edge(v, u), edge(z, v),
                              edge(z, w), edge(z, u)])
                base.update([v, w, u])
                witnesses[z] = [{z, v, w}, {z, v, u}]
    spare = {('extra', i) for i in range(2)}
    base.update(spare)
    points = base | owners | set(witnesses)
    bad = conflicts(points, graph)
    safe = lambda f: not any(t <= f for t in bad)
    assert safe(base)
    assert all(len(t & base) == 2 for t in bad if t & base and t-base)
    assert all(safe({u for u in points if edge(u, v) in graph}) for v in points)
    # Disjoint triangles account for every nonbase point.
    cert = [frozenset(w[0]) for w in witnesses.values()]
    cert += [t for t in bad if t & owners and t & base]
    assert all(t in bad for t in cert)
    assert len(set().union(*cert)) == 3*len(cert)
    assert len(points)-len(cert) == len(base)
    for j in (0, 1):
        rows[j] = base-spare-{('v', z, 2-j) for z in witnesses}
    protected = set.union(*rows.values())
    def closed(s):
        return s | {u for u in points if any(edge(u, v) in graph for v in s)}
    inserted = {j: (s-closed(owners)) | owners for j, s in rows.items()}
    assert all(safe(s) for s in inserted.values())
    used = set()
    for x in owners:
        for f in first[x]:
            assert f | {x} in bad
            z = min(f)
            rec = set(f)
            for j, t in enumerate(witnesses[z]):
                assert frozenset(t) in bad and t-{z} <= inserted[j]-owners
                rec.update(t)
            assert not rec & used
            used.update(rec)

    classes = list(combinations(range(4), 2))
    for choices in product(classes, repeat=len(owners)):
        picks = dict(zip(sorted(owners), choices))
        planted = [set(), set()]
        for x, choice in picks.items():
            for j, block in enumerate(first[x]):
                planted[int(j not in choice)].update(block)
        earlier = set()
        for plant in planted:
            remainder = points-(protected | closed(owners) | set(witnesses)
                                | closed(plant) | earlier)
            induced = {e for e in graph if e <= remainder}
            assert rank(remainder, induced) == len(remainder)
            comp = remainder | plant
            assert safe(comp) and not comp & earlier
            assert comp & closed(owners) == plant
            assert all(not comp & v for v in inserted.values())
            earlier.update(comp)
            for ys in powers(owners):
                active = plant & closed(ys)
                cost = min(len(d) for d in powers(active) if safe((comp-d) | ys))
                assert cost == 2*len(ys)
    return len(classes)**len(owners)


def scales():
    # Substitute log_2(C); constants here only check the finite arithmetic.
    for j in (16, 24, 32):
        c = 2**(4*j)
        b, f, h, t = 2, 2**j, 2**(j//2), 2**j
        w, a, l = c*c//(4*j), 64*j, c//(64*j)
        r, size, d = h*t, 2+4*b, 2**(2*j-1)
        assert w-b*c-b*c*c/a-(c+1)*f*(1+size*r) > c*(2*l+1)
        assert l-(b+1)*r > b*(d+f*a+size*f*r)
        assert f*t-d-f*a > 0
        assert f*t-2*d-f*a < 0  # No surplus guaranteed when deficit equals bill.


if __name__ == '__main__':
    scales()
    print("Common starts, full reservations and all two-way splits:", example())
