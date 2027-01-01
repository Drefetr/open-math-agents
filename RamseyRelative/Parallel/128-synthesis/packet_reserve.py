"""Exact local checks for PacketReserve. No Ramsey tables or preprint oracle."""
from fractions import Fraction as F
from itertools import combinations, product


def edges(n):
    return {frozenset((i, (i+1) % n)) for i in range(n)}


def neighbours(E, v):
    return set().union(*(e-{v} for e in E if v in e))


def independent(E, S):
    return not any(e <= S for e in E)


def safe(E, S):
    for e in E:
        if e <= S:
            tips = set.intersection(*(neighbours(E, v) for v in e))
            if not tips or tips & S:
                return False
    return True


def update(E, w, users, s, B, theta):
    Z = sum(w[v] for v in users)
    p = min(1, max(theta, Z/B))
    if p == 1:
        return [(F(1), w)]
    rest = {v for v in users if w[v]}
    classes = []
    for v in sorted(users):
        if v in rest:
            A = rest & neighbours(E, v)
            if sum(w[j] for j in A) > Z/s:
                assert independent(E, A)
                classes.append(A)
                rest -= A
    assert len(classes) <= s
    for v in rest:
        assert sum(w[j] for j in rest & neighbours(E, v)) <= Z/s
    alternatives = [(p/2, rest)] + [(p/(2*s), A) for A in classes]
    alternatives.append((1-sum(q for q, _ in alternatives), set()))
    return [(q, {v: a if v not in users else a/q if v in kept else F(0)
                 for v, a in w.items()}) for q, kept in alternatives if q]


def check_update():
    E = edges(7) | {frozenset((0, 7)), frozenset((2, 7))}
    users = set(range(7))
    for s, B, theta in product((1, 3, 8), (5, 24, 100), (F(1, 3), F(1, 8))):
        w = {v: F(v+1, 2) for v in range(8)}
        out = update(E, w, users, s, B, theta)
        assert sum(q for q, _ in out) == 1
        for v in w:
            assert sum(q*z[v] for q, z in out) == w[v]
            def cost(z):
                return z[v]*sum(z[j] for j in neighbours(E, v))
            delta = sum(q*cost(z) for q, z in out)-cost(w)
            assert delta <= (2*w[v]*B/s if v in users else 0)


def subsets(S):
    for i in range(len(S)+1):
        for A in combinations(S, i):
            yield set(A)


def check_packet():
    # A cycle packet. Consecutive labels share a tip, nonconsecutive
    # labels share an edge. Extra bare contacts use their own users.
    I, V = set(range(5)), set(range(5, 16))
    E = edges(5) | {frozenset((5, 6)), frozenset((6, 7))}
    for v, ids in enumerate(({0, 2}, {0, 2}, {2, 4}, {0, 1}, {1}, {3}, {4}, {1, 2}, {2, 3}, {3, 4}, {4, 0}), 5):
        E.update(frozenset((v, i)) for i in ids)
    assert safe(E, I)
    for i in I:
        assert safe(E, neighbours(E, i) & V)
    for X in subsets(V):
        if independent(E, X):
            blocked = set().union(*(neighbours(E, v) & I for v in X))
            assert safe(E, X | (I-blocked))
    J = {0, 2}
    for X in subsets(V):
        if independent(E, X):
            hit = {i for i in J for v in X if v in neighbours(E, i)
                   and not neighbours(E, i) & neighbours(E, v)}
            assert safe(E, X | (J-hit))


def check_law():
    theta = F(1, 3)
    # Adjacent points with disjoint lists, including unequal multiplicity.
    K = 3
    for j, k in product(range(K+1), repeat=2):
        joint = theta**(j+k)*theta**(K-j)*theta**(K-k)
        assert joint == (theta**K)**2
    for L in (4, 11, 50):
        assert theta**L/(theta**L)**2 == 3**L
        m = F(1, 31)
        sigma = L*m/(K+1+L*m)
        assert sigma*(K+1)/L == (1-sigma)*m


if __name__ == "__main__":
    check_update()
    check_packet()
    check_law()
    print("Packet reserve: weighted updates, safety, overlap and mixing passed.")
