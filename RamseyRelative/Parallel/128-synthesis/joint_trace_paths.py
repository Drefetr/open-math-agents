"""JointTracePaths, direct physical checks with standard library."""
from itertools import combinations, product
from random import Random
from candidate_reset import safe
from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from trace_anchors import install


def rebuild(g, P, I, Y, red, blue, masks=None):
    H = {v: g[v]-Y for v in g if v not in Y}
    assert not red & blue and all(not H[v] & P for v in red | blue)
    if masks is None:
        masks = {i: red | blue for i in I}
    remote = {i: {v for v in masks[i] if not H[v] & H[i]} for i in I}
    for S in remote.values():
        for part in [S & red, S & blue]:
            assert all(not H[v] & part for v in part)
    out = install(H, set(), [H[i] | (P-{i}) | (blue & remote[i]) for i in sorted(I)])
    for i in I:
        for v in red & remote[i]:
            edge(out, i, v)
    return H, remote, out


def physical(rng):
    P = {0, 1}
    g = graph(10, [(0, 2), (0, 3), (1, 4), (1, 5), (6, 7)])
    for x, y in combinations(range(2, 10), 2):
        if rng.random() < .29:
            common = g[x] & g[y]
            if all(not g[v] & common for v in common):
                edge(g, x, y)
    old = conflicts(g)
    c = max(len(s) for s in subs(g) if safe(s, old))
    for Y in (set(), {rng.choice(range(2, 10))}):
        pool = set(range(6, 10))-Y
        red = {v for v in pool if rng.randrange(2)}
        blue = pool-red
        masks = {i: set() for i in P}
        for i in P:
            for v in rng.sample(sorted(pool), len(pool)):
                part = red if v in red else blue
                if not masks[i] & g[v] & part:
                    masks[i].add(v)
        for I in subs(P)[1:]:
            H, remote, out = rebuild(g, P, I, Y, red, blue, masks)
            f, new = conflicts(H), conflicts(out)
            assert f <= new
            top = [s for s in subs(H) if len(s) == c and safe(s, f)]
            bad = {i for i in I if any(s & P == {i} and not s & remote[i] for s in top)}
            extra = set(out)-set(H)
            assert all(len(e & extra) <= 1 for e in new)
            size = max(len(s)+sum(safe(s | {v}, new) for v in extra)
                       for s in subs(H) if safe(s, new))
            assert size <= c+1 and (size > c) == bool(bad)
            used = set().union(*remote.values())
            extra_edge = any(g[v] & part & used for part in [red, blue] for v in used & part)
            yield (size > c, bool(f-old), any(len(e) == 3 for e in f), extra_edge)


def cycle(q, l):
    g = {}
    P = [add(g) for _ in range(l)]
    D, V, options, switch = [], [], [], []
    As, Bs = [], []
    for j in range(q):
        d, a, b, v = [add(g) for _ in range(4)]
        D.append(d)
        V.append(v)
        As.append(a)
        Bs.append(b)
        edge(g, a, b)
        edge(g, b, v)
        edge(g, v, d)
        row = [add(g) for _ in range(2*l)]
        options.append(row)
        for x in row:
            edge(g, x, a)
            edge(g, x, d)
        edges = []

        def tree(S):
            if len(S) > 1:
                u, w = add(g), add(g)
                edges.append((u, w))
                edge(g, u, w)
                for z, part in [(u, S[::2]), (w, S[1::2])]:
                    for point in part:
                        edge(g, z, point)
                    tree(part)
        tree(row)
        switch.append(edges)
    edge(g, V[0], V[1])
    for j in range(q):
        for a, x in enumerate(options[j]):
            for b, y in enumerate(options[(j+1) % q]):
                if (a//l ^ b//l) != int(j == q-1):
                    edge(g, x, y)
    labels, pendants = [], []
    for i in P:
        labels.append(add(g))
        edge(g, i, labels[-1])
        for row in options:
            y = add(g)
            for v in row+[i]:
                edge(g, y, v)
            pendants.append(add(g))
            edge(g, y, pendants[-1])
    c = q*(2*l+1)+l*(q+1)
    assert triangle_free(g)
    for j, row in enumerate(options):
        for S in subs(row):
            free = sum(any(not g[x] & S for x in e) for e in switch[j])
            assert free+len(S) == 2*l-1+bool(S)
    for omit in range(q):
        used = set()
        for i in P:
            T = {i} | (set(labels)-{labels[i]}) | set(pendants)
            for j in range(q):
                if j == omit:
                    T.update([As[j], V[j]])
                else:
                    x = options[j][l*int(j < omit)+i]
                    T.update([x, Bs[j]])
                    assert x not in used and g[x] & g[i]
                    used.add(x)
                for pair in switch[j]:
                    T.add(next(v for v in pair if not g[v] & T))
            assert len(T) == c and T & set(P) == {i} and not T & set(D)
            assert all(not g[x] & T for x in T)
            assert all(len(g[d] & T) == 1 for d in D)
    red = set(D[1:]) | {V[0]}
    blue = set(V[1:]) | {D[0]}
    H, remote, out = rebuild(g, set(P), P, set(), red, blue)
    assert triangle_free(out) and len(out) == len(H)+l
    assert all(R == red | blue for R in remote.values())
    # Any private maximum avoiding the veto needs one available option
    # at each target. Verify incompatibility directly from physical edges.
    assert all(any(g[x] & set(choice) for x in choice) for choice in product(*options))
    return q*l


if __name__ == "__main__":
    rng = Random(151)
    tests = [t for _ in range(24) for t in physical(rng)]
    print("Trials, excess, lost supports, marked, omitted constraints:", len(tests), *map(sum, zip(*tests)))
    assert 0 < sum(t[0] for t in tests) < len(tests)
    print("Private witnesses:", cycle(4, 2)+cycle(5, 2))
