"""Local overlap and profile tests, independent of extremal order."""
from itertools import permutations
from all_link_types import cap, profiles, filtered, ring
from shared_relay_loss import edge, forbidden, induced


def check(G, P, U, V, Y, level, shared=frozenset()):
    W = set(G)-set(P)-{'h'}-Y
    rows = {i: G[i] & W for i in P}
    R = set().union(*rows.values())
    assert len(R) == sum(map(len, rows.values()))
    assert not any(G[x] & R for x in (U | V) & W)
    assert all((G[i] & W) >= shared for i in P)
    out = induced(G, set(G)-W)
    sites = {i: ('a'+i, 'b'+i) for i in P}
    for j, i in enumerate(P):
        a, b = sites[i]
        for v in rows[i] | ((U & W)-R):
            edge(out, a, v)
        for v in rows[i] | ((V & W)-R):
            edge(out, b, v)
        for k, owner in enumerate(P):
            if k < j:
                edge(out, sites[owner][0], b)
            if k != j:
                for z in U & rows[owner]:
                    edge(out, a if j > k else b, z)
    assert len(out)-len(G) == len(P)-1-len(Y)
    old, new = forbidden(G), forbidden(out)
    assert all(e in new for e in old if e <= W)
    for j, i in enumerate(P):
        a, b = sites[i]
        assert all(frozenset((a, sites[k][1])) in new for k in P[j+1:])
        for z in U & W:
            assert any(frozenset((s, z)) in new for s in (a, b))
    assert cap(out) <= cap(G)
    for t in range(level, 4):
        T, actual = profiles(G, t), profiles(out, t)
        images = {}
        for w in W | set(P):
            lift = set()
            for pair in T[w]:
                if pair <= W:
                    lift.add(pair)
                for i in P:
                    if i in pair and pair-{i} <= W:
                        lift.update((pair-{i}) | {s} for s in sites[i])
                if w in V and 'h' in pair and pair-{'h'} <= V & W:
                    lift.update((pair-{'h'}) | {sites[i][1]} for i in P)
            expected = filtered(lift, t)
            assert images.setdefault(T[w], expected) == expected
            assert all(actual[z] == expected for z in sites.get(w, (w,)))
    return len(U & R), len(V & R)


def control(P):
    G = {}
    for i in P:
        edge(G, 'h', 'q'+i)
        edge(G, i, 'q'+i)
    U = {'q'+i for i in P}
    rim = ring(G, 'r', 7, ['h'])
    U.update([rim[1], rim[-1]])
    V = set(rim[2:-1])
    edge(G, '0', rim[1])
    edge(G, '1', rim[-1])
    # The private centre edge and the surviving V-edge are lower type.
    ring(G, 'd', 2, ['1'])
    return G, U, V


if __name__ == '__main__':
    centres = ('0', '1', '2')
    G, U, V = control(centres)
    for order in permutations(centres):
        assert check(G, order, U, V, {'r2', 'r5'}, 2) == (5, 0)
    # A common V point becomes isolated after deletion.
    edge(G, '2', 'r3')
    assert check(G, centres, U, V, {'r2', 'r4', 'r5'}, 2) == (5, 1)
    # An intact shared higher component and residual bare overlap.
    G = {}
    K = set(ring(G, 'k', 5, ['h', 'i']))
    A = ring(G, 's', 7, ['h'])
    edge(G, 'i', 'q')
    edge(G, 'h', 'q')
    assert check(G, ('i',), {'q', A[1], A[-1]}, set(A[2:-1]), set(), 2, K) == (1, 0)
    print('six centre orders, isolated V overlap and shared higher component passed')
