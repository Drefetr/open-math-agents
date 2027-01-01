"""PacketClearing. Finite proof checks with no Ramsey table input."""
from itertools import combinations
from random import Random
from record_splits import e, pairs, conflicts, subsets, safe, rank

rng = Random(151)


def conversion():
    done = triangles = 0
    for _ in range(180):
        v = set(range(7))
        j = {0, 1, 2}
        a = {0, 1}
        edges = {f for f in pairs(v) if not f <= j and rng.random() < .47}
        if any(all(f in edges for f in pairs(t)) for t in combinations(v, 4)):
            continue
        bad = conflicts(v, edges)
        c = rank(v, bad)
        tops = [s for s in subsets(v) if safe(s, bad)]
        bonus = rng.randrange(2)
        deficit = min(c-len(s)-bonus*int(2 in s) for s in tops if a <= s)
        if deficit < 0:
            continue
        h = len(a)+deficit
        deleted = {x for x in v-j if rng.random() < .22}
        out = {(x, i) for x in v-deleted
               for i in range(rng.randrange(3) if x in a else 1+bonus*int(x == 2))}
        f = {p for p in pairs(out) if frozenset(x for x, i in p) in edges}
        intrinsic = conflicts(out, f)
        copies = {y for y in out if y[0] in a}
        p = {y for y in out-copies if any(e(y[0], x) in bad for x in a)}
        w = 0
        for t in subsets(out):
            if not safe(t, intrinsic):
                continue
            u = {x for x, i in t-copies}
            cost = min(len(z) for z in subsets(u-j) if safe((u-z)|a, bad))
            w = max(w, len(t & copies)+cost)
        assert rank(out, intrinsic) <= c-h+w
        core = copies | p
        assert rank(core, conflicts(core, f)) <= w
        rest = out-core
        def live(y):
            residual = conflicts(y, f)
            return [pair for pair in pairs(y) if pair in f and pair not in residual
                    and any(frozenset([i]+[x for x, _ in pair]) in bad for i in a)]
        triangles += bool(live(rest))
        for z in subsets({y for y in rest if y[0] not in j}):
            if not live(rest-z):
                assert rank(rest-z, conflicts(rest-z, f)) <= c-h
        done += 1
    assert done and triangles
    print("copy conversions", done, "with live triangles", triangles)


def module(m):
    x, u, v, z, t = [list(range(m*i, m*(i+1))) for i in range(5)]
    edges = {e(u[i], v[j]) for i in range(m) for j in range(i, m)}
    for i in range(m):
        edges.add(e(z[i], t[i]))
        edges.update(e(a, b) for a in (z[i], x[i]) for b in (u[i], v[i]))
    j = set(x)
    ext = set(u+v+z+t)
    bad = conflicts(ext|j, edges)
    frozen = conflicts(ext, edges)
    for b in subsets(j):
        # Keep the original conflicts even where an unchosen tip is absent.
        obligations = {r-b for r in bad if r <= ext|b}
        assert rank(ext, obligations) == 2*m+1-int(b == j)
    for i in range(m):
        top = set(u[i:]+v[:i+1]+t)
        assert safe(top, frozen) and not safe(top|j, bad)
        assert safe((top-{u[i]})|j, bad)
    if m <= 4:
        for size in range(m+1):
            for d in combinations(ext, size):
                left = ext-set(d)
                residual = conflicts(left, edges)
                clears = all(not {u[i], v[i]} <= left or e(u[i], v[i]) in residual
                             for i in range(m))
                if clears:
                    assert size == m
    print("ordered diagonals", m)


def packets():
    path = {e(i, i+1) for i in range(3)}
    cycle = path | {e(3, 4), e(4, 0)}
    for d in subsets({0, 3}):
        assert rank(set(range(4))-d, path) == 2-int(len(d) == 2)
    for d in (set(), {0}):
        assert rank(set(range(5))-d, cycle) == 2
    for m, q in ((3, 1), (13, 2), (101, 7)):
        c = 4*m*(q+1)+2
        for b in range(m+1):
            exact = 2*m*(2*q+1)+2*m+1+b-(q+1)*b*(b >= 2)-(b == m)
            assert c-exact == (1 if not b else 0 if b == 1 else q*b+1+(b == m))
        assert c-((q+1)*m+1) == 2*m+1+m*(q+1)+2*m*q
        assert m+2*m*(q+1)+m*q == 3*m*(q+1)
    print("packet identities ok")


if __name__ == "__main__":
    conversion()
    for m in range(3, 6):
        module(m)
    packets()
