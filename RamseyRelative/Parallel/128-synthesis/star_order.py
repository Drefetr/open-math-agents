"""Direct local checks for StarOrder.md. Standard library only."""
from itertools import combinations
from random import Random
from record_splits import e, rank, conflicts, pairs
from anchor_fibres import nbr


def short(x, y, g):
    nx, ny = nbr(x, g), nbr(y, g)
    return y in nx or nx & ny or any(e(i, j) in g for i in nx for j in ny)


def marks(v, g):
    return g - conflicts(v, g)


def process(v, g, order, exact=True):
    v, g = set(v), set(g)
    old_marks = marks(v, g)
    bill = len(old_marks)
    for x, y in order:
        if short(x, y, g):
            return (x, y)
        z = max(v)+1
        row = nbr(x, g) | nbr(y, g)
        if exact:
            cap = rank(v, conflicts(v, g))
        g.add(e(x, y))
        g.update(e(z, i) for i in row)
        v.add(z)
        bill += len(nbr(x, old_marks)) + len(nbr(y, old_marks))
        assert len(marks(v, g)) == bill
        if exact:
            assert rank(v, conflicts(v, g)) <= cap
    return None


def controls():
    v = set(range(6))
    assert process(v, set(), [(0,1),(2,3),(4,5),(1,2),(3,4),(5,0)]) == (5,0)
    stars = [(x, (x+d) % 6) for x in (0, 2, 4) for d in (1, -1)]
    assert process(v, set(), stars) is None
    assert process(v, set(), [(0,1),(0,3),(2,1),(2,3)]) == (2,3)
    # Ends 0 and 4 at proposal distance four can share a neighbour.
    assert process(v | {6}, {e(0,6), e(4,6)}, [(0,1),(2,1),(2,3),(4,3)]) is None
    print("Order and distance controls passed")


def samples():
    rng = Random(151)
    count = marked = 0
    for _ in range(140):
        v = set(range(10))
        t = set(range(6))
        g = {a for a in pairs(v) if not a <= t and rng.random() < .22}
        if any(all(a in g for a in pairs(s)) for s in combinations(v, 4)):
            continue
        # Start with a bipartite cycle, discard edges until the path tests hold.
        f = {e(i, (i+1) % 6) for i in t if not short(i, (i+1) % 6, g)}
        for i, j in pairs(t):
            if nbr(i, g) & nbr(j, g) and short(i, j, f):
                f = {a for a in f if i not in a}
        if not f:
            continue
        order = [(x, y) for x in (2, 0, 4) for y in (5, 1, 3) if e(x, y) in f]
        assert process(v, g, order) is None
        marked += any(a & set().union(*f) for a in marks(v, g))
        count += 1
    assert marked and count
    print(count, "hosts,", marked, "using marked terminals")


def incidence(q):
    # Binary polynomial arithmetic modulo x or x^2+x+1.
    def times(a, u):
        prod = 0
        while a:
            if a & 1:
                prod ^= u
            a >>= 1
            u <<= 1
            if u & q:
                u ^= {2: 2, 4: 7}[q]
        return prod

    n = q*q
    order = [(u*q+v, n+a*q+(v ^ times(a, u)))
             for u in range(q) for v in range(q) for a in range(q)]
    f = {e(i, j) for i, j in order}
    assert len(f) == q**3
    assert all(len(nbr(i, f) & nbr(j, f)) <= 1 for i, j in combinations(range(n), 2))
    g = set()
    for i in range(2*n):
        g.update(pairs({i, 2*n+2*i, 2*n+2*i+1}))
    assert process(set(range(6*n)), g, order, exact=False) is None
    print(2*n, "marked terminals,", len(order), "legal steps (distance and marks)")


if __name__ == "__main__":
    controls()
    samples()
    for size in (2, 4):
        incidence(size)
