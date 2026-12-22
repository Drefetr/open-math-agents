"""Verify the small crossing argument of Crossing.md. Python 3.10+, no dependencies."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("Enable assertions")


def labels(G):
    # Used to speed up isomorphism tests, never sufficient for pruning.
    p = [0]*len(G)
    while True:
        sig = [(p[i], tuple(sorted(p[y] for y in nb))) for i, nb in enumerate(G)]
        rank = {s:j for j, s in enumerate(sorted(set(sig)))}
        q = [rank[s] for s in sig]
        if p == q:
            return [[i for i, x in enumerate(q) if x == j] for j in range(len(rank))]
        p = q


def iso(G, H):
    p, q = labels(G), labels(H)
    if list(map(len, p)) != list(map(len, q)):
        return False
    for blocks in product(*(permutations(part) for part in q)):
        m = dict(zip(sum(p, []), (x for part in blocks for x in part)))
        if all({m[j] for j in nb} == H[m[i]] for i, nb in enumerate(G)):
            return True
    return False


@cache
def graphs(n):
    seen = defaultdict(list)
    if n % 2:
        seen[(2,)*n].append([{(i-1)%n, (i+1)%n} for i in range(n)])
    for G in graphs(n-1) if n > 5 else []:
        for mask in range(1, 1<<(n-1)):
            S = {i for i in range(n-1) if mask >> i & 1}
            if any(G[i] & S for i in S):
                continue
            F = [nb | ({n-1} if i in S else set()) for i, nb in enumerate(G)] + [S]
            group = seen[tuple(sorted(map(len, F)))]
            if not any(iso(F, H) for H in group):
                group.append(F)
    return sum(seen.values(), [])


def parts(n, edges):
    p = list(range(n))
    for i, j in edges:
        a, b = p[i], p[j]
        p = [a if x == b else x for x in p]
    return p


def pair(i, j):
    return (min(i,j), max(i,j))


def feasible(G, X, Y, O, A):
    n = len(G)
    if len(set(zip(O,A))) < n:
        return False
    oo = {pair(O[i],O[j]) for i,j in Y}
    aa = {pair(A[i],A[j]) for i,j in X}
    for i,j in combinations(range(n),2):
        if O[i] == O[j] and pair(A[i],A[j]) in aa and j not in G[i]:
            return False
        if A[i] == A[j] and pair(O[i],O[j]) in oo and j not in G[i]:
            return False
    for i,j in X:
        # No second adjacent outside position sharing the two active neighbours.
        left = {O[k] for k in range(n) if A[k] == A[i]}
        right = {O[k] for k in range(n) if A[k] == A[j]}
        if any(pair(O[i],z) in oo for z in left & right):
            return False
    return True


def exceptions(n, X, Y, O):
    # All ways to sign the crossings, allowing unsigned positions.
    signs = [[]]
    for v in range(n):
        adj = [i for i in range(v) if (i,v) in X]
        signs = [s+[z] for s in signs for z in [1,-1,0] if all(s[i]+z == 0 for i in adj)]
    oo = sorted({pair(O[i],O[j]) for i,j in Y})
    k = [oo.index(pair(O[i],O[j])) for i,j in Y]
    possible = set()
    for sign in signs:
        forced = {}
        for (i,j), z in zip(Y,k):
            a,b = sign[i],sign[j]
            if a*b == -1:
                continue
            request = -(a or b)
            if not request or forced.setdefault(z,request) != request:
                break
        else:
            if not forced:
                return []
            possible.add(tuple(sorted(forced.items())))
    return [c for c in product((-1,1), repeat=len(oo))
            if not any(all(c[i] == v for i,v in f) for f in possible)]


def test(G):
    n = len(G)
    E = [(i,j) for i,nb in enumerate(G) for j in nb if i < j]
    count = Counter()
    # The missing all-X labelling is the single outside centre case.
    for mask in range(1, 1<<len(E)):
        X = [e for t,e in enumerate(E) if not (mask >> t & 1)]
        Y = [e for t,e in enumerate(E) if mask >> t & 1]
        O,A = parts(n,X),parts(n,Y)
        if not feasible(G,X,Y,O,A):
            continue
        count['patterns'] += 1
        if not X:
            continue  # all crossings and OO admit a good colouring together
        bad = exceptions(n,X,Y,O)
        if bad:
            count['exceptions'] += 1
            U = Counter(x for e in X for x in e)
            V = Counter(x for e in Y for x in e)
            assert n == 8 and sorted(U.values()) == [2]*5 and sorted(V.values()) == [2]*4
            assert len(U.keys() & V.keys()) == 1
            assert len({O[i] for i in V}) == 4 and len({A[i] for i in V}) == 1
            oo = sorted({pair(O[i],O[j]) for i,j in Y})
            assert len(oo) == 4 and len(bad) == 2
            for colors in bad:
                for i,j in combinations(range(4),2):
                    if set(oo[i]) & set(oo[j]):
                        assert colors[i] != colors[j]
    return count


if __name__ == '__main__':
    for n, expected in enumerate([(1,1,0), (2,4,0), (15,73,0), (85,421,1)], 5):
        total = sum((test(G) for G in graphs(n)), Counter())
        got = len(graphs(n)), total['patterns'], total['exceptions']
        print(n, 'graphs, labellings with Y, exceptions', got)
        assert got == expected


def spoke_check(G):
    """For each possible spoke choice, mark all compatible link colourings."""
    edges = [(i,j) for i,nb in enumerate(G) for j in nb if i < j]
    count = 1 << len(edges)
    all_bits = (1<<count)-1
    red = [sum(1<<u for u in range(count) if u >> k & 1) for k in range(len(edges))]
    covered = 0
    for coloring in product((0,1),repeat=len(G)):
        ok = all_bits
        for k,(i,j) in enumerate(edges):
            if coloring[i] == coloring[j]:
                ok &= ~red[k] if coloring[i] else red[k]
        covered |= ok
        if covered == all_bits:
            return count
    raise AssertionError('Some colouring of a triangle-free link cannot be extended.')


if __name__ == '__main__':
    for n in range(5,8):
        count = sum(spoke_check(G) for G in graphs(n))
        print(n,'link colourings extended',count)
        assert count == (32,192,4992)[n-5]
