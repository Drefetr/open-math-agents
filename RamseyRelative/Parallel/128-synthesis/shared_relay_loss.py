"""Finite checks of shared relay payments and split triangle blockers."""
from itertools import combinations
from functools import lru_cache


def subsets(V):
    for n in range(len(V)+1):
        for S in combinations(sorted(V), n):
            yield set(S)


def forbidden(G):
    f = set()
    for i in G:
        for j in G[i]:
            tips = G[i] & G[j]
            if not tips:
                f.add(frozenset((i, j)))
            for k in tips:
                assert not tips & G[k]
                f.add(frozenset((i, j, k)))
    return f


def safe(F, S):
    return not any(e <= S for e in F)


def edge(G, u, v):
    G.setdefault(u, set()).add(v)
    G.setdefault(v, set()).add(u)


def bare_rank(G):
    assert all(len(e) == 2 for e in forbidden(G))

    @lru_cache(None)
    def alpha(V):
        if not V:
            return 0
        for x in V:
            if len(G[x] & V) <= 1:
                return 1+alpha(V-{x}-G[x])
        v = max(V, key=lambda w: len(G[w] & V))
        rest = V-{v}
        return max(alpha(rest), 1+alpha(rest-G[v]))
    return alpha(frozenset(G))


def induced(G, removed):
    return {u: row-removed for u, row in G.items() if u not in removed}


def install(G, rows):
    result = induced(G, set())
    for j, row in enumerate(rows):
        for v in row:
            edge(result, 'site'+str(j), v)
    return result


def linear(b):
    G = {}
    X = {'X'+str(i) for i in range(b)}
    Y = {'Y'+str(i) for i in range(b)}
    for i in range(b):
        edge(G, 'X'+str(i), 'Y'+str(i))
    for v in X | Y:
        edge(G, v, v[0].lower())
        edge(G, v, 't'+v)
    for v in 'xy':
        edge(G, v, v+'leaf')
    P = {'p'+str(i) for i in range(b+1)}
    for v in P:
        for w in ('x', 'y', v+'leaf'):
            edge(G, v, w)
    R = induced(G, {'t'+v for v in X | Y})
    U = set().union(*(R[v] for v in P))
    rows = [U]+[X | (U-{'x'})]*b+[Y | (U-{'y'})]*b
    out = install(induced(R, P), rows)
    c = len(P)+2+b
    assert len(out)-len(R) == b
    assert (bare_rank(G), bare_rank(R), bare_rank(out)) == (c+b, c, c)
    if b <= 3:
        W = set(R)-P
        for row in subsets(W):
            if any(G[x] & row for x in row):
                continue
            assert len(row & (X | Y)) <= b
            if any(R[v] <= row for v in P):
                assert not row & (X | Y)
    return b, c


def split():
    R = {}
    for a, b in ('XY', 'aX', 'bY', 'ab', 'au', 'bv', 'wa', 'wb',
                 'wu', 'wv', 'fu', 'fv', 'gu', 'gv', 'ta', 'tb', 'tf'):
        edge(R, a, b)
    F = forbidden(R)
    tops = [S for S in subsets(R) if safe(F, S)]
    c = max(map(len, tops))
    assert c == 5 and all(S & set('XY') for S in tops if len(S) == c)
    U = R['w']
    assert safe(F, U)
    losses = [U & R[x] for x in 'XY']
    assert losses == [{'a'}, {'b'}]
    rows = [(U-L) | {x} for L, x in zip(losses, 'XY')]
    G = install(induced(R, {'w'}), rows)
    out = forbidden(G)
    excess = [S for S in subsets(G) if len(S) > c and safe(out, S)]
    assert excess and all({'site0', 'site1', 'a', 'b'} <= S for S in excess)
    # ab retains tip t after the relay is removed.
    return len(excess)


if __name__ == '__main__':
    print('gain, output cap', [linear(i) for i in (1, 2, 3, 4, 5)])
    print('split excesses', split())
