"""Checks for StaircaseReturns. Standard library, no graph database."""
from random import Random
from record_splits import e, pairs, safe, rank, conflicts, subsets


def adj(v, edges):
    a = {x: set() for x in v}
    for u, w in edges:
        a[u].add(w)
        a[w].add(u)
    return a


def install(v, edges, labels, rows):
    ext = v-labels
    out = {p for p in edges if p <= ext}
    sites = set()
    for x, lists in rows.items():
        for i, row in enumerate(lists):
            s = ('site', x, i)
            sites.add(s)
            assert row <= ext
            out.update(e(s, y) for y in row)
    return ext | sites, out


def maxima(v, edges):
    # Enumerate every independent union of open-neighbourhood classes.
    assert conflicts(v, edges) == edges
    groups = {}
    for i, row in adj(v, edges).items():
        groups.setdefault(frozenset(row), set()).add(i)
    reps = {next(iter(g)): g for g in groups.values()}
    f = {p for p in edges if p <= reps.keys()}
    sizes = [(sum(len(reps[i]) for i in s), s)
             for s in subsets(reps) if safe(s, f)]
    c = max(a for a, s in sizes)
    return c, [set().union(*(reps[i] for i in s)) for a, s in sizes if a == c]


def family(h):
    t = 2*h+4
    a = [set(range(i*t, (i+1)*t)) for i in range(5)]
    x, y, w, u = [i*t for i in range(4)]
    v = set().union(*a)
    g = {e(i, j) for k in range(5) for i in a[k] for j in a[(k+1)%5]}
    g.remove(e(x, y))
    for i in range(h, t):
        g.remove(e(w, y+i))
        g.remove(e(u, 4*t+i))
    c, tops = maxima(v, g)
    assert c == 2*t and len(tops) == 5
    assert all(a[i] | a[(i+2)%5] in tops for i in range(5))
    n = adj(v, g)
    rest = v - {x, y} - n[x] - n[y]
    assert rest == a[3]
    # No independent row hits all tops, by class representatives.
    z = set(range(1, h+1))
    reps = {}
    for i, row in n.items():
        reps.setdefault(frozenset(row), i)
    assert all(any(not s & top for top in tops)
               for s in subsets(reps.values()) if safe(s, g))
    ext = v-z-{x, y}
    opts = ext-n[x]
    r, tight = maxima(opts, {p for p in g if p <= opts})
    assert r+1 == c-h and len(tight) == 2
    assert all(s & {u, w} for s in tight)
    assert min(len(n[i] & n[x] & ext) for i in opts) == h-1
    rows = [n[x]]*h
    for i, cost in [(w, h-1), (u, h)]:
        assert len(n[x] & n[i]) == cost
        rows.append((n[x]-n[i]) | {i})
    out, edges = install(v-z, g, {x, y}, {x: rows, y: [n[y]-z]})
    assert len(out) == 5*t+1 and maxima(out, edges)[0] == c


def mixed():
    rng = Random(151)
    tested = triangles = joint = 0
    for _ in range(600):
        v = set(range(9))
        labels = {0, 1, 2}
        ext = v-labels
        g = set()
        for p in pairs(sorted(v)):
            if p <= labels or rng.random() > .44:
                continue
            a, b = p
            n = adj(v, g)
            if safe(n[a] & n[b], g):
                g.add(p)
        bad = conflicts(v, g)
        n = adj(v, g)
        sets = [s for s in subsets(v) if safe(s, bad)]
        h = {x: rng.randrange(3) for x in labels}
        boost = {x for x in labels if rng.random() < .7}
        rows, veto = {}, {}
        for x in labels:
            rows[x] = [n[x]]*(h[x]+1)
            veto[x] = set()
            if x not in boost:
                continue
            rows[x] = []
            for budget in [0, 0]+list(range(1, h[x]+1)):
                d = set(rng.sample(sorted(n[x]), min(budget, len(n[x]))))
                row = n[x]-d
                for i in sorted(ext-n[x]):
                    if not n[i] & row and rng.random() < .6:
                        row.add(i)
                        veto[x].add(i)
                rows[x].append(row)
        def bound(s):
            a = labels & s
            b = len(a & boost)
            if len(a) == 1 and b and s & veto[next(iter(a))]:
                b = 0
            return len(s)+sum(h[x] for x in a)+b
        cap = max(map(bound, sets))
        out, edges = install(v, g, labels, rows)
        assert len(out) == len(v)+sum(h.values())+len(boost)
        assert rank(out, conflicts(out, edges)) <= cap
        tested += 1
        triangles += any(len(p) == 3 for p in bad)
        joint += len(boost) > 1
    print(tested, "mixed installations,", triangles, "with triangles,", joint, "multi-boost")


if __name__ == "__main__":
    for h in (3, 4, 7, 12):
        family(h)
    print("separation and full output ranks passed")
    mixed()
