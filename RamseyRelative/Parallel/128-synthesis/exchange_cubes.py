"""Direct checks of ExchangeCubes.md. Standard library only."""
from random import Random
from functools import lru_cache
from itertools import combinations
from record_splits import e, rank, conflicts, pairs, safe, subsets
from anchor_fibres import nbr


def witness(t, i, p, row, g):
    return (t & p == {i} and safe(t & row, g)
            and all(nbr(x, g) & row for x in t & row))


def install(v, g, a, b, rows, veto):
    left = v - (veto-b)
    out = {edge for edge in g if edge <= left}
    out.update(e(i, j) for i in b for j in a & left)
    new = {}
    for i, row in rows.items():
        if i in veto:
            continue
        z = max(v)+1+i
        new[i] = z
        out.update(e(z, x) for x in (row & left) | (b-{i}))
    return left | set(new.values()), out, new


def samples():
    rng = Random(151)
    v = set(range(11))
    a, b = {0, 1}, {2, 3, 4}
    p = a | b
    trials = excess = marked = 0
    for trial in range(120):
        g = {s for s in pairs(v-p) if rng.random() < (.12 if trial % 2 else .43)}
        for x in v-p:
            for y in ({x-5} if trial % 2 and x < 10 else
                      rng.choice([{0,1}, {0}, {1}, {2}, {3}, {4}, set()])):
                g.add(e(x, y))
        if any(all(s in g for s in pairs(t)) for t in combinations(v, 4)):
            continue
        bad = conflicts(v, g)
        c = rank(v, bad)
        rows = {}
        for i in b:
            opts = [r for r in subsets(v-p) if nbr(i, g) <= r and safe(r, bad)
                    and all(not (nbr(x, g) & (b-{i})) for x in r)
                    and all(not (nbr(x, g) & r) for x in nbr(i, g) if e(i, x) in bad)]
            rows[i] = rng.choice(opts)
        for veto in (set(), {rng.choice(sorted(b)), rng.choice(sorted(v-b))}):
            w, f, new = install(v, g, a, b, rows, veto)
            outbad = conflicts(w, f)
            assert rank(w, outbad) <= c+1
            for i, z in new.items():
                # Actual excesses using just this new point versus old row witnesses.
                for t in combinations(sorted(v), c):
                    t = frozenset(t)
                    actual = t <= w and safe(t | {z}, outbad)
                    expected = (not (t & veto) and safe(t, bad)
                                and witness(t, i, p, rows[i], g))
                    assert actual == expected
                    excess += actual
            trials += 1
            marked += any(len(s) == 3 for s in bad)
    assert excess and marked
    print(trials, "installations,", marked, "with triangles,", excess, "excess traces")


def independence(v, g):
    adj = {i: nbr(i, g) for i in v}

    @lru_cache(None)
    def solve(t):
        if not t:
            return 0
        x = max(t, key=lambda i: len(t & adj[i]))
        if not (t & adj[x]):
            return len(t)
        return max(solve(t-{x}), 1+solve(t-{x}-adj[x]))
    return solve(frozenset(v))


def control(h, paired):
    a = set(range(h))
    b = {6*h}
    twins = set(range(6*h, 7*h+1))
    v = set(range(7*h+1))
    g = set()
    for j in a:
        ring = [j+r*h for r in range(5)]
        g.update(e(x, y) for x, y in zip(ring, ring[1:]+ring[:1]))
        g.add(e(h+j, 5*h+j))
        g.update(e(5*h+j, t) for t in twins)
        if paired and j % 2 == 0:
            g.add(e(h+j, h+j+1))
    assert conflicts(v, g) == g
    c = 3*h+1
    assert independence(v, g) == c
    for s in subsets(a):
        row = nbr(6*h, g) | {4*h+j for j in s}
        ok = not paired or all(not {j,j+1} <= s for j in range(0, h, 2))
        w, f, _ = install(v, g, a, b, {6*h: row}, set())
        assert conflicts(w, f) == f and independence(w, f) == c+int(ok)
        if ok:
            t = twins | {j+h*r for j in a for r in ((1,3) if j in s else (2,4))}
            assert safe(t, g) and witness(t, 6*h, a | b, row, g)
            for u in subsets(s):
                swap = (t - {h+j for j in u}) | u
                assert len(swap) == c and safe(swap, g)


if __name__ == "__main__":
    samples()
    for h in (2, 4):
        for paired in (True, False):
            control(h, paired)
    print("Joint swaps and obstructed pentagon families passed")
