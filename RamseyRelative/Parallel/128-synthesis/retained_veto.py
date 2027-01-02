"""Small physical tests of the retained-label matching and veto bill."""
from itertools import product
from shared_relay_loss import edge, forbidden, induced, safe, subsets
from shared_blockers import matching


def cap(g, omit=frozenset()):
    F = forbidden(g)
    return max(len(T) for T in subsets(g.keys()-omit) if safe(F, T))


def veto(h, R, m):
    out = induced(h, set())
    for v in range(max(h)+1, max(h)+m+1):
        out[v] = set()
        for a in R:
            edge(out, v, a)
    assert cap(out) == max(cap(h), cap(h, R)+m)
    return out


def price(r):
    A = set(range(r))
    g = {}
    for i in A:
        edge(g, i, r+i)
    h = induced(g, set())
    edge(h, r, r+1)
    assert cap(g) == cap(h) == cap(veto(h, A, 1)) == r
    assert cap(induced(h, A)) == r-1
    v = 2*r
    for x in [r, r+1, v+1, v+2]:
        edge(g, v, x)
    edge(g, v+1, v+2)
    h = induced(g, {v})
    edge(h, r, r+1)
    assert cap(g) == r+2
    assert cap(veto(h, A, 1)) == r+1
    assert cap(induced(h, A)) == r


def retained():
    # A retained tip makes a pair selectable, with a distinct
    # representative for either endpoint projection.
    g = {}
    for x, y in [(0, 2), (0, 3), (2, 3), (1, 4)]:
        edge(g, x, y)
    assert cap(g, {0, 1}) == 3
    assert cap(induced(g, {0, 1})) == 2
    veto(g, {0, 1}, 2)


def rectangle():
    # Left 0,1 and right 2,3 with private bare rows. Middle 12
    # supplies contacts only on a common subrectangle.
    A = set(range(4))
    P, Q = set(range(4, 8)), set(range(8, 12))
    g = {}
    for i in A:
        for x in (4+2*i, 5+2*i):
            edge(g, i, x)
    for x in (4, 6, 8, 10):
        edge(g, x, 12)
    G = forbidden(g)
    C = cap(g)
    h = induced(g, set())
    for x, y in product(P, Q):
        if not g[x] & g[y]:
            edge(h, x, y)
    F = forbidden(h)
    assert G <= F and all(len(e) == 2 for e in F)
    tested = 0
    for T in subsets(h.keys()-A):
        if not safe(F, T):
            continue
        D = {a: T & g[a] for a in A}
        assert len(T)+len(A)-matching(D) <= C
        for x, y in product(T & P, T & Q):
            assert g[x] & g[y] == {12}
            tested += 1
    assert tested > 0
    veto(h, A, 1)


if __name__ == "__main__":
    price(3)
    price(5)
    retained()
    rectangle()
    print("Retained veto: cap identity, marked replacement, live tips and rectangles passed.")
