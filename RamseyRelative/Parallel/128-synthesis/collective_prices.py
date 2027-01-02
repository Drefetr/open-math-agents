"""Exact checks of the simultaneous price construction."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe


def index_test():
    n = 5
    E = {(i, (i+1) % n) for i in range(n)}
    law = [(F(1, 5), {i, (i+2) % n}) for i in range(n)]
    q = F(2, 5)
    for b in range(3, 8):
        r = q/(1+q*q)
        nxt = [(q*r, set(range(n, 2*n)))]
        for prob, S in law:
            nxt.append((prob*(1-(1+q)*r), S | {x+n for x in S}))
            nxt.append((prob*r, S | {2*n}))
        law, q = nxt, r
        E = E | {(x, y+n) for x, y in E} | {(y, x+n) for x, y in E}
        E.update((2*n, n+x) for x in range(n))
        n = 2*n+1
        assert sum(p for p, _ in law) == 1 and q*b > 1
        assert all(sum(p for p, S in law if i in S) == q for i in range(n))
        assert all(all(i not in S or j not in S for i, j in E) for _, S in law)
        if b == 3:
            example = n, E, b, law
    return example


def physical(k, E, b, law):
    a = 2*k+2
    p = (b+1)*k*a
    V, edges = set(), []

    def group(size=1):
        S = set(range(len(V), len(V)+size))
        V.update(S)
        return S

    def join(A, B):
        edges.extend(product(A, B))

    u, v = sorted(group(k)), sorted(group(k))
    x, y = group(), group()
    D = set(u+v) | y
    join(x, y)
    public, leaves, helpers, extra = set(), set(), set(), set()
    A, X, mates = [], [], []
    for i in range(k):
        edges.append((u[i], v[i]))
        A.append(group(a))
        join(x | y | {u[i], v[i]}, A[i])
        public |= A[i]
        X.append([group(a) for _ in range(b)])
        for Y in X[i]:
            join({u[i]} | x, Y)
            L = group(a)
            leaves |= L
            edges.extend(zip(sorted(Y), sorted(L)))
        for t in (u[i], v[i]):
            h, l = group(), group()
            join(h, {t} | A[i] | l)
            helpers |= h
            extra |= l
            mates.append((i, t, h, l))
    for i, j in E:
        edges.append((u[i], u[j]))
        for t in range(b):
            join(X[i][t], X[j][t])
    left, right = group(p), group(p)
    edges.extend(zip(sorted(left), sorted(right)))
    join({min(leaves)}, left)
    G = links(edges, V)
    H = links(edges, V-D)
    assert all(not H[xkey] for xkey in H if xkey & x and xkey & public)
    assert all(not L for e, L in H.items() if e & helpers and e & public)
    assert all(not L or all(frozenset(pair) not in G for pair in combinations(L, 2))
               for L in G.values())
    C, s = 2*p+k+1+2*k, 2*p+2*k
    base = public | leaves | extra | right
    top = base | y | set(v)
    tops = [top, base | x | set(v)]
    assert safe(base, H) and len(base) == s
    for i in range(k):
        tops.append((top-{v[i]}) | {u[i]})
        key = frozenset((u[i], v[i]))
        assert G[key] == A[i]
        # Only pairs in a triangle through the erased edge can lose support.
        for w in A[i]:
            for t in key:
                assert G[frozenset((t, w))]-key
        assert safe((top | {u[i]})-A[i], G)
    for i, t, h, l in mates:
        T = top if t == u[i] else (top-{v[i]}) | {u[i]}
        tops.append((T-l) | h)
    options = set.union(*(Z for row in X for Z in row))
    tops.append((top-leaves-right) | options | left)
    assert set.union(*tops) == V
    assert all(len(T) == C and safe(T, G) for T in tops)
    rng = Random(151)
    for _ in range(24):
        S = rng.choice(law)[1]
        B = {i for i in range(k) if rng.randrange(2)}
        J = {u[i] for i in S} | {v[i] for i in B} | (y if rng.randrange(2) else set())
        T = top | J
        for i in S:
            if i in B:
                T -= A[i]
            else:
                T.remove(v[i])
        assert safe(T, G)
        assert C-len(T-J) == len(J)+(a-1)*len(S & B)
    def colour(i, classes, skip):
        if i == k:
            return classes
        if i == skip:
            return colour(i+1, classes, skip)
        for t, block in enumerate(classes):
            if not any((i, j) in E or (j, i) in E for j in block):
                trial = classes.copy()
                trial[t] = block | {i}
                result = colour(i+1, trial, skip)
                if result is not None:
                    return result
        return None

    assert colour(0, [set() for _ in range(b)], None) is None
    for i in range(k):
        partition = colour(0, [set() for _ in range(b)], i)
        W = set.union(*(X[j][t] for t, row in enumerate(partition) for j in row))
        assert len(W) == (k-1)*a and safe(W | x, H)
    for _, S in law:
        W = set.union(set(), *(X[i][0] for i in S))
        assert safe(W | x, H)
    print("Sharp paired gates, maximum witnesses and conditional counts:", k, a, C, s)


if __name__ == "__main__":
    data = index_test()
    print("Exact marginal laws verified through 191 indices")
    physical(*data)
