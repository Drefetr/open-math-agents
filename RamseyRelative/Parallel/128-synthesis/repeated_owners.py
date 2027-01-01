"""Local diagnostics for RepeatedOwners, without order searches."""
from itertools import combinations, product
from random import Random

from clearing_triples import edge
from selective_targets import data, safe, sides, subsets


def colour_tests():
    # Coordinates of the first owner. Normalise one omitted colour to zero.
    for p in range(1, 5):
        for x in range(5):
            ends = [x, (x+1) % 5]
            choices = [{((v-z) % 5) % 2 for z in (0, p) if v != z} for v in ends]
            assert any(i in choices[0] and 1-i in choices[1] for i in (0, 1))
    # Formula for the auxiliary ticket that defeats a nonpermutation.
    rng = Random(151)
    count = 0
    for _ in range(100):
        z = [0]+[rng.randrange(5) for j in range(4)]
        if len(set(z)) == 5:
            continue
        j = next(i for i in range(1, 5) if z[i] != i)
        pi = {0: 0, j: (z[j]-j) % 5}
        rest = iter(sorted(set(range(5))-set(pi.values())))
        for i in range(1, 5):
            if i != j:
                pi[i] = next(rest)
        s = [(pi[i]-z[i]) % 5 for i in range(5)]
        assert len({(s[i]+i) % 5 for i in range(5)}) < 5
        for offset in range(5):
            assert len({(s[i]+z[i]+offset) % 5 for i in range(5)}) == 5
        count += 1
    print("Auxiliary shift tests:", count)


def arcs(rng):
    trials = nonedges = 0
    V = set(range(8))
    for _ in range(130):
        E = {e for e in sides(V) if rng.random() < .38}
        if any(sides(T) <= E for T in combinations(V, 4)):
            continue
        t, f = data(V, E)
        P = {}
        for x in rng.sample(range(8), 3):
            allowed = [I for I in subsets(V-{x}) if safe(I, E)]
            P[x] = rng.choice(allowed)
        forbidden = {edge(x, y) for x, I in P.items() for y in I}
        nonedges += len(forbidden-E)
        rho = max(len(S) for S in subsets(V) if safe(S, t | f | forbidden))
        out = E.copy()
        for j, (x, I) in enumerate(P.items()):
            u = 8+2*j
            out.update([edge(u, u+1), edge(x, u)])
            out.update(edge(y, u+1) for y in I)
        actual, bare = data(set(range(14)), out)
        assert actual == t and bare == f | (out-E)
        # Check the installed rank independently by optimizing the three
        # site edges with their exterior choices fixed.
        best = 0
        for S in subsets(V):
            if safe(S, t | f):
                score = len(S)
                for i in range(8, 14, 2):
                    score += any(all(edge(x, v) not in bare for x in S)
                                 for v in (i, i+1))
                best = max(best, score)
        assert best == rho+3
        W = V-P.keys()
        T, F = data(W, E & sides(W))
        assert max(len(S) for S in subsets(W) if safe(S, T | F)) <= rho
        trials += 1
    print("Exact arc rank and deletion checks, nonedge arcs:", trials, nonedges)


def block():
    # One small incidence restriction with two main labels in the same
    # independent class, a shifted auxiliary, and two helpers.
    D = {edge(x, (x+1) % 5) for x in range(5)}
    core = set(range(5))
    V = core.copy()
    E = D.copy()
    leaves = set()

    def fresh():
        x = len(V)
        V.add(x)
        return x

    def leaf(x):
        y = fresh()
        leaves.add(y)
        E.add(edge(x, y))

    def tip(S):
        z = fresh()
        E.update(edge(z, x) for x in S)
        leaf(z)

    labels = [fresh() for _ in range(8)]
    cols = {i: {} for i in range(8)}
    targets = {e: e for e in D}
    adj = {i: {(i-1) % 5, (i+1) % 5} for i in core}
    for i in core:
        E.update(edge(labels[i], x) for x in adj[i] | {i})
        tip(adj[i] | {i})
    for i, j in product([0, 2, 5], [6, 7]):
        shift = (j-4 if i == 5 else 0)
        for k in range(5):
            x, y = fresh(), fresh()
            e = edge(x, y)
            targets[e] = edge(i, j)
            E.add(e)
            for v in e:
                E.update([edge(labels[i], v), edge(labels[j], v)])
                leaf(v)
            tip(e)
            cols[i][x], cols[i][y] = k, (k+1) % 5
            cols[j].update({v: (cols[i][v]-shift) % 5 for v in e})
            if i in core:
                z = [1, 1, 2, 4, 4][k]
                v = x if k == z else y
                E.update(edge(v, w) for w in (adj[i] if z == 2 else {i}))
    for c in cols.values():
        E.update(edge(x, y) for x, y in combinations(c, 2)
                 if (c[x]-c[y]) % 5 in (1, 4))
    T, bare = data(V, E)
    assert len(bare) == len(leaves)
    U = V-set(labels)
    ext = E & sides(U)
    t, F = data(U, ext)
    assert {e for e in ext-F if any(e | {z} in T for z in labels)} == set(targets)
    for e, R in targets.items():
        assert {i for i, z in enumerate(labels) if e | {z} in T} == set(R)
        for f, Q in targets.items():
            if R & Q and not e & f:
                assert not safe(e | f, F)
    assert safe(leaves | core, t | F)
    assert safe(leaves | set(labels) | {0, 2}, T | bare)
    out = ext.copy()
    sites = set()
    for i in range(len(labels)):
        x, y = fresh(), fresh()
        sites.update([x, y])
        out.add(edge(x, y))
        if i in core:
            out.add(edge(x, i))
            out.update(edge(y, w) for w in adj[i])
    tri, b = data(U | sites, out)
    assert tri == t and b == F | (out-ext)
    print("Incidence restriction targets, new sites:", len(targets), len(sites))


if __name__ == "__main__":
    colour_tests()
    arcs(Random(151))
    block()
