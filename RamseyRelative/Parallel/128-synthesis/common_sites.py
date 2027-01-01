"""Constructed controls for CommonSites. No search over hosts."""
from itertools import combinations
from protected_payment import edge, host, safe, subsets
from spine_refunds import graph, attach
from array_returns import neighbours


def conflicts(g):
    # List triangles by their edges, checking K4 exclusion at the same time.
    nbr = {a: neighbours(g, a) for a in set().union(*g)}
    result = set()
    for a, b in g:
        tips = nbr[a] & nbr[b]
        assert not any(nbr[t] & tips for t in tips)
        if not tips:
            result.add(edge(a, b))
        result.update(frozenset((a, b, t)) for t in tips)
    return result


def core():
    # Three positions, one index triple and six selector triangles.
    ids = range(3)
    x, y, s = [[c+str(i) for i in ids] for c in "xys"]
    a = [[f"a{i}{j}" for j in range(6)] for i in ids]
    b = [[f"b{i}{j}" for j in range(6)] for i in ids]
    g = set()
    for i in ids:
        for j, v in enumerate(b[i]):
            g.add(edge(v, x[i] if j < 3 else y[i]))
            g.update(edge(v, u) for u in a[i])
    for tri in zip(*a):
        g |= graph(tri)
    fixed = set()
    for i, j in combinations(ids, 2):
        w, u, v = [f"{c}{i}{j}" for c in "wuv"]
        g |= graph((x[i], y[j], w))
        g.update(edge(u, t) for t in (y[i], x[j], v))
        fixed.update([w, v])
        for owner in (x[i], y[j]):
            ring = [w]+[f"{w}{owner}{h}" for h in range(4)]
            for t in ring[1:]:
                g.add(edge(t, t+"l"))
                fixed.add(t+"l")
            for r, t in zip(ring, ring[1:]+ring[:1]):
                g |= graph((owner, r, t))
    old = conflicts(g)
    rows = {s[i]: neighbours(g, x[i]) | neighbours(g, y[i]) for i in ids}
    for i in ids:
        assert not neighbours(g, x[i]) & neighbours(g, y[i])
        assert safe(old, rows[s[i]])
        for v in rows[s[i]]:
            if any(edge(owner, v) in old for owner in (x[i], y[i])):
                assert not neighbours(g, v) & rows[s[i]]
    out = attach(g | {edge(x[i], y[i]) for i in ids}, rows)
    new = conflicts(out)
    cap = len(fixed)+18+3
    for i, j in combinations(ids, 2):
        r = fixed.union(*(a[h] if h in (i, j) else b[h] for h in ids))
        t = r | {y[i], x[j]}
        assert len(t) == cap-1 and safe(old, t | {x[i]}) and safe(old, t | {y[j]})
        assert {v for v in s if safe(new, t | {v})} == {s[i], s[j]}
        assert safe(new, t | {s[i], s[j]})
        for h in set(ids)-{i, j}:
            deleted = {x[h], y[h], s[h]}
            assert safe(conflicts({e for e in out if not e & deleted}), t | {s[i], s[j]})
        for chosen in subsets(s):
            best = max(len(r)+len(f) for f in subsets(set(x+y) | chosen) if safe(new, r | f))
            assert (best > cap) == ({s[i], s[j]} <= chosen)


def protected_unit():
    # M(2)=5, C5 minus one vertex is the private path, d=1.
    terminals = set("abc")
    g = set()
    for a, b in combinations(sorted(terminals), 2):
        path = [a]+[a+b+str(i) for i in range(4)]+[b]
        g.update(edge(x, y) for x, y in zip(path, path[1:]))
    assert host(g) == g
    vertices = set().union(*g)
    independent = [s for s in subsets(vertices) if safe(g, s)]
    for z in vertices:
        for state in [False, True]:
            assert max(len(s) for s in independent if z not in s and bool(s & terminals) == state) == 6+state


def glue():
    g = {edge(a+str(i), a+str((i+1) % 5)) for a in "ab" for i in range(5)}
    rows = {str(i): neighbours(g, "a"+str(i)) | neighbours(g, "b"+str(i)) for i in (0, 2)}
    h = attach(g | {edge("a"+s, "b"+s) for s in rows}, rows)
    assert host(h) == h
    assert max(len(s) for s in subsets(set().union(*h)) if safe(h, s)) == 4


if __name__ == "__main__":
    core()
    protected_unit()
    glue()
    print("Common sites: conflicting exteriors, damaged support, protected unit and gluing passed")
