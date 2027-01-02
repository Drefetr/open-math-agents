"""Simultaneous compression, conditional prices and the chromatic control."""
from itertools import combinations, product
from random import Random

from common_blockers import tau
from repeated_opening import links, safe
from two_tables import subsets


def compress(H, pairs, S, R):
    Z, rows = set(), {}
    for i, edges in H.items():
        used = set()
        count = 0
        for e in edges:
            if e <= S and not (e & used):
                used.update(e)
                count += 1
                if count == R:
                    break
        Z.update(used)
        if count < R:
            for x in used:
                rows[i, x] = {y for e in edges if x in e and e <= S for y in e}
    for tips in pairs.values():
        Z.update(sorted(tips & S)[:R])
    mate = {}

    def augment(l, seen):
        for y in rows[l]-Z:
            if y not in seen:
                seen.add(y)
                if y not in mate or augment(mate[y], seen):
                    mate[y] = l
                    return True
        return False

    for l in rows:
        augment(l, set())
    W = Z | set(mate)
    assert W <= S and len(W) <= (4*len(H)+len(pairs))*R
    return W


def traces(H, pairs, J):
    return ({e for i in J for e in H[i]} |
            {frozenset([v]) for f in pairs if f <= J for v in pairs[f]})


def abstract(rng):
    S = set(range(rng.randint(4, 9)))
    D = set(range(rng.randint(2, 5)))
    H = {i: {frozenset(rng.sample(sorted(S), 2))
             for _ in range(rng.randint(1, 7))} for i in D}
    pairs = {frozenset(e): {rng.choice(sorted(S))} for e in combinations(D, 2)
             if rng.random() < .2}
    R = rng.randint(1, 4)
    W = compress(H, pairs, S, R)
    for J in subsets(D):
        E = traces(H, pairs, J)
        assert tau(E, W) >= min(R, tau(E, S))
    return len(W) < len(S)


def physical(rng):
    V = set(range(8))
    D = set(range(3))
    U = V-D
    edges = []
    for e in combinations(V, 2):
        if rng.random() < .42:
            test = links(edges+[e], V)
            if not any(f <= L for L in test.values() for f in test):
                edges.append(e)
    G, F = links(edges, V), links(edges, U)
    old = [T for T in subsets(V) if safe(T, G)]
    C = max(map(len, old))
    ground = [T for T in subsets(U) if safe(T, F)]
    s = max(map(len, ground))
    cliques = ({e for e, L in G.items() if not L} |
               {e | {v} for e, L in G.items() for v in L})
    mixed = [e for e in cliques if e & D and e & U and safe(e & U, F)]
    H = {i: {e & U for e in mixed if e & D == {i}} for i in D}
    pairs = {e: {v for f in mixed if f & D == e for v in f & U}
             for e in G if e <= D}
    refs = [(traces(H, pairs, J), C-max(len(T-J) for T in old if J <= T))
            for J in subsets(D) if safe(J, G)]
    P = {v for e in G if e & D for v in e & U}
    R = max(d for _, d in refs)

    def loss(W):
        return max([C-s]+[d-tau(E, W) for E, d in refs])

    values = {frozenset(T): loss(T) for T in ground}
    for T in ground:
        W = compress(H, pairs, T, R)
        assert W <= P
        assert loss(W) == values[frozenset(T)] <= C-len(T)
    count = 0
    for I in ground:
        price = min(v for W, v in values.items() if W <= P and safe(W | I, F))
        assert price <= C-max(len(T) for T in ground if I <= T)
        if len(I) == 1 and price:
            x, = I
            copies = set(range(8, 8+price))
            owner = {i: (x if i in copies else i) for i in U | copies}
            out = links([e for e in combinations(owner, 2)
                         if frozenset(owner[y] for y in e) in F], owner)
            assert max(len(T) for T in subsets(set(owner)) if safe(T, out)) <= C
            count += 1
    return count


def rings(k, a):
    # D is an odd cycle here. Use actual physical groups and leaf contacts.
    V, edges = set(), []
    def group(n):
        S = set(range(len(V), len(V)+n))
        V.update(S)
        return S
    D = list(sorted(group(k)))
    x = group(1)
    public = [group(a) for _ in D]
    X = [[group(a) for _ in D] for _ in range(2)]
    leaves = set()
    for i in D:
        edges.append((i, (i+1) % k))
        for v in public[i] | X[0][i] | X[1][i]:
            edges.extend(product({i} | x, {v}))
        for row in X:
            edges.extend(product(row[i], row[(i+1) % k]))
            L = group(a)
            leaves.update(L)
            edges.extend(zip(sorted(row[i]), sorted(L)))
    p = 3*k*a
    left, right = group(p), group(p)
    edges.extend(zip(sorted(left), sorted(right)))
    edges.extend(product({min(leaves)}, left))
    G, F = links(edges, V), links(edges, V-set(D))
    assert all(not any(e <= L for e in G) for L in G.values() if L)
    assert all(not L or e & x or L == x for e, L in G.items())
    top = set.union(leaves, right, *public)
    assert safe(top, G) and safe(top, F) and len(top) == 2*p
    refs = [J for J in subsets(D) if safe(J, G)]
    assert all(J | K != set(D) for J in refs for K in refs)
    classes = [set(D[:-1:2]), set(D[1:-1:2]), {k-1}]
    assert all(J in refs for J in classes)
    for J in refs:
        original = top-set.union(set(), *(public[i] for i in J))
        assert safe(original | J, G) and len(original) == 2*p-a*len(J)
    for missing in D:
        W = set.union(*(X[(i-1) % 2][(i+missing) % k] for i in range(1, k)))
        assert safe(W | x, F)
        for J in refs:
            if missing not in J:
                assert sum(len(W & (X[0][i] | X[1][i])) for i in J) == a*len(J)
    # A ring subset realizing a local optimum can be filled out groupwise.
    worst = min(max(a*(len(J)-len(J & B)-len(J & E)) for J in classes)
                for B, E in product(refs, repeat=2))
    assert worst == a > k
    y = group(1)
    plus = links(edges + list(product(y, x | set.union(*public))), V)
    assert safe(top | x, plus) and safe(top | y, plus)
    assert not safe(top | x | y, plus)
    assert all(plus[frozenset(x | {v})] == y and not F[frozenset(x | {v})]
               for v in set.union(*public))
    for J in refs:
        S = top-set.union(set(), *(public[i] for i in J))
        assert safe(S | J | y, plus)
        assert len(S | y) == 2*p+1-a*len(J)
    return worst


if __name__ == "__main__":
    rng = Random(151)
    print("Strict compressions in 100 abstract trials:", sum(abstract(rng) for _ in range(100)))
    print("Copy outputs checked in 80 graphs:", sum(physical(rng) for _ in range(80)))
    print("Local ring prices:", rings(5, 8), rings(7, 10))
