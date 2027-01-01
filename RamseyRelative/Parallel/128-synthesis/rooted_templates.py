"""Small checks of RootedTemplates. Standard library only."""
from itertools import combinations, product
from random import Random

from contact_tables import add, edge, subs, triangle_free
from heavy_wiring import graph
from trace_omissions import independent_rank


def independent(G, S):
    return all(not S & G[x] for x in S)


def rooted():
    # Edge and pentagon only as regression templates.
    rng = Random(151)
    count = 0
    for F, s, prev in [(graph(2, [(0, 1)]), 1, 0),
                       (graph(5, [(i, (i+1) % 5) for i in range(5)]), 2, 2)]:
        m = len(F)
        assert max(len(S) for S in subs(F) if independent(F, S)) == s
        for v in F:
            assert len(F[v]) >= m-prev-1
            for dsize in range(1, 4):
                owners = set(range(m-1+dsize))
                D = set(range(dsize))
                B = owners-D
                for U in subs(B):
                    if len(U) > m-prev-1:
                        continue
                    root = sorted(F[v])+sorted(set(F)-{v}-F[v])
                    f = dict(zip(sorted(U)+sorted(B-U), root))
                    f.update({x: v for x in D})
                    Q = graph(len(owners), [(i, j) for i, j in combinations(owners, 2)
                                            if f[i] in F[f[j]]])
                    assert triangle_free(Q)
                    for I in subs(owners):
                        if not I & D and len(I) <= s:
                            continue
                        if independent(Q, I):
                            assert I & D and not I & U and len(I & B) <= s-1
                            assert len(I & D) >= len(I)-s+1
                            count += 1
                    for _ in range(3):
                        images = {i: rng.randrange(m) for i in owners}
                        for I in subs(owners):
                            used = {images[i] for i in I}
                            if independent(F, used):
                                assert sum(max(0, sum(images[i] == x for i in I)-1)
                                           for x in F) >= len(I)-s
    return count


def realize(p, t, family):
    g = graph(p, [])
    owners = set(g)
    mates, options = {}, {}
    for i in owners:
        options[i] = []
        for _ in range(t):
            pair = set()
            for _ in range(2):
                x, y = add(g), add(g)
                pair.add(x)
                mates[x] = y
                edge(g, i, x)
                edge(g, x, y)
                edge(g, y, (i+1) % p)
                for _ in range(2):
                    edge(g, y, add(g))
            options[i].append(pair)
    fillers = [add(g) for _ in owners]
    controlled = set(mates) | set(fillers)
    allowed = []
    for E in family:
        for chosen in product(*(options[i] for i in owners-E)):
            allowed.append({fillers[i] for i in E}.union(*chosen))
    q, n = 2*p*t+2*p+1, len(allowed)
    U, V, P = [[[add(g) for _ in range(q)] for _ in allowed] for _ in range(3)]
    for i in range(n):
        for u, v in zip(U[i], V[i]):
            edge(g, u, v)
        forbidden = (controlled-allowed[i]) | set(V[i])
        forbidden.update(x for j in range(n) if j != i for x in U[j])
        for z, x in product(P[i], forbidden):
            edge(g, z, x)
    assert triangle_free(g)
    assert sum(len(g[i]) for i in owners) == len(set().union(*(g[i] for i in owners)))
    return g, mates, options, 4*p*t+n*q+q+2*p


def physical(p, t, family):
    g, mates, options, c = realize(p, t, family)
    owners = set(range(p))
    templates = [graph(p, pairs) for pairs in subs(list(combinations(owners, 2)))]
    templates = [Q for Q in templates if triangle_free(Q)]
    best, checks = len(mates)+1, 0
    masks = {x: 1 << x for x in g}
    all_nodes = (1 << len(g))-1
    # Direct ranks of actual graphs. When the new site is used its
    # entire independent row is excluded. Otherwise rank cannot rise.
    for Q in templates:
        out = {x: N.copy() for x, N in g.items()}
        for x in owners:
            out[x].update(Q[x])
        assert triangle_free(out)
        alpha = independent_rank(out)
        assert alpha(all_nodes) <= c
        if not any(Q.values()):
            assert alpha(all_nodes) == c
        for flips in subs(mates):
            J = {x if x in flips else y for x, y in mates.items()}
            assert independent(out, J)
            D = {i for i in owners if all(opt & flips for opt in options[i])}
            row_rank = alpha(all_nodes-sum(masks[x] for x in J))
            survivor = any(D <= E and independent(Q, E) for E in family)
            assert (row_rank == c) == survivor
            if row_rank < c:
                best = min(best, len(flips))
            checks += 1
    return best, checks


def separate():
    # Every cross wiring on two B vertices with fixed base edge and two roots.
    family = [{0, 1}, {0, 2}, {1, 3}]
    g, mates, _, c = realize(4, 1, family)
    J = set(mates.values())
    count = 0
    for X, Y in product(list(subs([0, 1])), repeat=2):
        Q = graph(4, [(0, 1)]+[(2, v) for v in X]+[(3, v) for v in Y])
        if not triangle_free(Q):
            continue
        out = {x: N.copy() for x, N in g.items()}
        for x in Q:
            out[x].update(Q[x])
        z = add(out)
        for y in J:
            edge(out, y, z)
        assert triangle_free(out)
        gain = independent_rank(out)((1 << len(out))-1) <= c
        assert gain == (X == {0} and Y == {1})
        count += gain
    assert count == 1
    # Expected number of missed traces under all independent assignments.
    F = graph(5, [(i, (i+1) % 5) for i in range(5)])
    B = set(F)
    D = set(range(5, 8))
    traces = [S for S in subs(B | D) if S & D and independent(F, S & B)]
    total = 0
    for choices in product(F, repeat=len(D)):
        rows = dict(zip(sorted(D), choices))
        total += sum(all(not F[rows[i]] & S for i in D & S) for S in traces)
    assert total == sum((len(B)-len(set().union(*(F[x] for x in B & S))))**len(D & S)
                        * len(B)**len(D-S) for S in traces)


if __name__ == '__main__':
    separate()
    print('Separate neighbourhoods and miss expectation passed')
    print('Rooted witnesses:', rooted())
    for p, t, F, target in [(3, 1, [{0, 1}, {0, 2}, {1, 2}], 1),
                            (2, 2, [set(), {0}, {1}, {0, 1}], 4),
                            (3, 1, [{0}, {1, 2}], 1)]:
        best, checked = physical(p, t, F)
        print('Minimum flips:', best, 'physical tests:', checked)
        assert best == target
