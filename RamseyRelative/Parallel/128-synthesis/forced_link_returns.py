"""Check forced returns on actual cliques, with no Ramsey-order search."""
from itertools import combinations
from shared_relay_loss import edge, forbidden, induced, safe, subsets


def blockers(original, q, H):
    return [e-{q} for e in original if q in e and e-{q} <= H.keys()]


def rounds(original, H, K, seed):
    conflicts = forbidden(H)
    S = set(seed)
    while safe(conflicts, S):
        yield S
        more = {q for q in K-S
                if all(not safe(conflicts, S | B) for B in blockers(original, q, H))}
        if not more:
            return
        S = S | more


def controlled(n, depth):
    # Take an odd or even cycle as A. All labels are strings.
    A = ['x'+str(i) for i in range(n)]
    g = {}
    K = set(A) | {'a'}
    common = {'t'}
    left, right = {'z'}, {'a'}
    added, paths, blocks = [], {}, []
    edge(g, 'a', A[0])
    edge(g, 'a', 'z')
    edge(g, 't', 'w')
    blocks.extend([{'a', 'z'}, {'t', 'w'}])
    for i, x in enumerate(A):
        y = A[(i+1) % n]
        r = A[(i+2) % n]
        edge(g, x, y)
        u, v = 'u'+x, 'v'+x
        for j in (x, v, 'z'):
            edge(g, u, j)
        common.add(v)
        blocks.append({u, v})
        chain = ['q'+x+'_'+str(j) for j in range(depth)]
        paths[frozenset([x, y])] = chain
        K.update(chain)
        for q in chain:
            edge(g, q, r)
        s, t, b, c = ['port'+x+j for j in 'stbc']
        pent = [chain[0], s, b, c, t]
        for a1, a2 in zip(pent, pent[1:]+pent[:1]):
            edge(g, a1, a2)
        blocks.append(set(pent))
        left.update([s, t])
        right.update([chain[0], b])
        added.extend([(x, s), (y, t)])
        for prev, q in zip(chain, chain[1:]):
            point = 'b'+q
            edge(g, q, point)
            added.append((prev, point))
            left.add(point)
            right.add(q)
            blocks.append({q, point})
        added.append((chain[-1], 'z'))
    for q in K:
        edge(g, 'p', q)
        edge(g, 'w', q)
    old = forbidden(g)
    assert all(len(B) == 2 for B in blockers(old, 'p', g))
    # Verify the partition giving the upper bound on the original cap.
    blocks.append(set(A) | {'p'})
    assert set.union(*blocks) == set(g) and sum(map(len, blocks)) == len(g)
    cap = sum(max(len(S) for S in subsets(B) if safe(old, S)) for B in blocks)
    assert cap == 2*n+2*n+2+n*(depth-1)
    common.update(A)
    assert len(common | left) == len(common | right) == cap
    assert safe(old, common | left)
    assert safe(forbidden(induced(g, {'p', 'a'})), common | left)
    H = induced(g, {'p'})
    base = forbidden(H)
    for x, y in added:
        assert x in K and y not in K
        edge(H, x, y)
    new = forbidden(H)
    assert new == base | set(map(frozenset, added))
    assert safe(new, common | right)
    assert safe(forbidden(induced(H, {'a'})), (common | right)-{'a'})
    # Every possible seed forces the deleted point, so the last witness is sharp.
    for seed in blockers(old, 'p', H):
        seq = list(rounds(old, H, K, seed))
        assert 'a' in seq[-1]
        if seed in paths:
            for j in range(depth+1):
                assert seq[j] == seed | set(paths[seed][:j])
            assert 'a' in seq[depth+1]
    return cap


def small():
    # Verify closures and intersections against all actual maxima on small inputs.
    for n in (4, 5, 6):
        g = {}
        for i in range(n):
            edge(g, i, (i+1) % n)
            edge(g, n, i)
            edge(g, n+1, i)
        edge(g, n+1, n+2)
        old = forbidden(g)
        cap = max(len(S) for S in subsets(g) if safe(old, S))
        for p in g:
            H = induced(g, {p})
            new = forbidden(H)
            tops = [S for S in subsets(H) if len(S) == cap and safe(new, S)]
            cores = set()
            for B in blockers(old, p, H):
                bank = [S for S in tops if B <= S]
                if not bank:
                    continue
                D = frozenset(set.intersection(*bank) & g[p])
                assert all(R <= D for R in rounds(old, H, g[p], B))
                cores.add(D)
            minimal = [D for D in cores if not any(E < D for E in cores)]
            assert all(any(D <= S for D in minimal) for S in tops)
            for D, E in combinations(minimal, 2):
                assert not any(B <= D & E for B in blockers(old, p, H))


if __name__ == '__main__':
    small()
    for n, d in [(4, 1), (5, 3), (7, 6)]:
        controlled(n, d)
    print("Marked returns, exact cap witnesses, delayed closures and intersections passed.")
