"""Finite checks for MaskSlack. Uses no Ramsey tables."""
from itertools import combinations, product
from random import Random


def subsets(X):
    for k in range(len(X)+1):
        for s in combinations(X, k):
            yield set(s)


def edge(x, y):
    return frozenset((x, y))


def independent(S, E):
    return all(not e <= S for e in E)


def conflicts(V, E):
    triangles = {frozenset(t) for t in combinations(V, 3)
                 if all(edge(x, y) in E for x, y in combinations(t, 2))}
    return triangles | {e for e in E if not any(e < t for t in triangles)}


def sample_lifts():
    rng = Random(151)
    V, I, Q = set(range(5)), {5, 6}, {7, 8, 9}
    EQ = {edge(7, 8), edge(8, 9)}
    requests = {7: {5}, 8: {6}, 9: {5, 6}}
    count = marked = losses = excess = 0
    for _ in range(180):
        E = {edge(x, y) for x, y in combinations(V | I, 2)
             if not {x, y} <= I and rng.random() < .39}
        if any(all(edge(x, y) in E for x, y in combinations(t, 2))
               for t in combinations(V | I, 4)):
            continue
        F = conflicts(V | I, E)
        N = {i: {v for v in V if edge(i, v) in E} for i in I}
        b = {i: rng.randrange(1, 4) for i in I}
        c = max(len(U-I)+sum(b[i] for i in U & I)
                for U in subsets(V | I) if independent(U, F))
        Z = {v for v in V if rng.random() < .45}
        R = {s: set().union(*(N[i] for i in requests[s]))-Z for s in Q}
        if any(not independent(row, F) for row in R.values()):
            continue
        if any(edge(i, x) in F and edge(x, y) in E
               for s in Q for i in requests[s] for x, y in product(R[s], repeat=2)):
            continue
        if any(R[x] & R[y] for x, y in EQ):
            continue
        output = {e for e in E if e <= V} | EQ | {
            edge(s, v) for s in Q for v in R[s]}
        FO = conflicts(V | Q, output)
        assert EQ <= FO
        for U in subsets(V | Q):
            if not independent(U, FO):
                continue
            S, J = U & V, U & Q
            assert independent(S, F)
            T = set().union(*(requests[s] for s in J))
            assert independent((S-Z) | T, F)

            def cost(A):
                return min(len(D) for D in subsets(S)
                           if independent((S-D) | A, F))

            assert cost(T) <= len(S & Z)
            gain = max(sum(b[i] for i in A)-cost(A) for A in subsets(T))
            assert len(S)+gain <= c
            if len(U) == c+1:
                excess += 1
                for A in subsets(T):
                    assert cost(A) >= sum(b[i] for i in A)-len(J)+1
                used = set()
                packed = 0
                for f in F:
                    if len(f & T) == 1 and f-T <= S and not (f-T) & used:
                        assert (f-T) & Z
                        used.update(f-T)
                        packed += 1
                assert 2*packed >= cost(T)
            if len(J) <= gain:
                assert len(U) <= c
            count += 1
            losses += cost(T) > 0
            marked += any(len(e) == 3 for e in F)
    assert marked and losses and excess
    print("One-point excess witnesses:", excess)
    print("Safe outputs, marked host cases, positive corrections:", count, marked, losses)


def repeated_template():
    # A cycle with two nonadjacent reserved names.
    T = {0: {0, 1}, 1: {0}, 2: {1}}
    E = {edge(1, 2)}
    w, r = 5, 2
    for copies in product([A for A in subsets(T) if independent(A, E)], repeat=w-r):
        J = [s for A in copies for s in A]
        if J:
            seen = set().union(*(T[s] for s in J))
            assert len(J) <= (w-r)*len(seen) <= w*len(seen)-r


def full_rows():
    rng = Random(45)
    for _ in range(300):
        t, p, a = 4, 3, 64
        labels = set(range(24))
        muted = {i for i in labels if rng.random() < .3}
        b = {i: p+rng.randrange(3) for i in labels}
        r = sum(b.values())-p*len(labels)
        names = [set() for _ in range(t)]
        for _ in range(50):
            request = {rng.choice(sorted(labels))}
            request.update(i for i in muted if rng.random() < .2)
            main = request-muted
            block = min(main or request) % t
            names[block].update(request)
        bound = sum(sum(b[i] for i in S) for S in names)
        assert bound <= p*len(labels)+t*(p*len(muted)+r)
        assert bound-a*len(muted)//4 <= p*len(labels)+t*r


if __name__ == "__main__":
    sample_lifts()
    repeated_template()
    full_rows()
    print("Repeated template and muted-label accounting passed.")
