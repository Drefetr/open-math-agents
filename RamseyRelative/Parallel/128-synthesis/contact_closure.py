"""Small regressions for ContactClosure.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import powers, edge, rank, matching, maxima


def closure(tests, installed, domain, clash):
    released = set()
    rounds = []
    active = set()
    while True:
        step = {q for q in tests if q & installed <= released} - active
        if not step:
            return rounds, released
        active.update(step)
        rounds.append(step)
        released.update(p for q in step for c in q & domain
                        for p in installed if clash(c, p))


def cycle(n):
    # Rows are encoded by their endpoints on the large shore.
    rim = range(2*n)
    aux = range(2*n, 3*n)
    hub, z = 3*n, 3*n+1
    g = {edge(hub, x) for x in rim}
    for i, t in enumerate(aux):
        left = {2*i, 2*i+1}
        j = (i+1) % n
        right = {2*j, 2*j+1}
        g.update(edge(x, y) for x, y in product(left, right))
        g.update(edge(t, x) for x in left | right)

    def clash(i, j):
        return edge(i, j) in g

    def independent(t):
        return not any(clash(x, y) for x, y in combinations(t, 2))

    tests = set()
    for s in powers(range(n)):
        row = {x for x in rim if x//2 in s}
        allowed = {t for i, t in enumerate(aux) if not {i, (i+1) % n} <= s}
        q = frozenset(row | allowed | {z})
        assert len(q) + int(independent(row)) <= 2*n+1
        if len(q) == 2*n+1:
            tests.add(q)
    original = set(rim)
    f = set(range(0, 2*n-2, 4))
    assert independent(f) and len(f) == n//2
    rounds, released = closure(tests, f, original, clash)
    assert list(map(len, rounds)) == [1, len(tests)-1] and released == f
    assert all(any(q & f == {x} for q in rounds[1]) for x in f)
    assert all(z in q for q in tests) and z not in original

    # One representative per occupied class suffices for all original rows.
    rows = [r for r in powers(range(0, 2*n, 2)) if independent(r)]

    def solves(family):
        return next((r for r in rows if all(r & q for q in family)), None)

    core = tests.copy()
    assert solves(core) is None
    for q in tests:
        if solves(core-{q}) is None:
            core.remove(q)
    for q in core:
        k = solves(core-{q})
        assert k is not None and not k & q
        for x in q & original:
            assert any(clash(x, w) for w in k)
        for x, y in combinations(q & original, 2):
            if clash(x, y):
                a = next(w for w in k if clash(x, w))
                b = next(w for w in k if clash(y, w))
                t = next(w for w in set(aux)-q if clash(x, w) and clash(y, w))
                assert len({a, b, t}) == 3
    print(n, "classes,", len(tests), "tops,", len(core), "minimal tests")


def plateau():
    a, b = {0, 1}, {2, 3, 4, 5}
    g = {edge(i, j) for i, j in combinations({2, 3, 4}, 2)}
    o = {(0, 3), (0, 4), (0, 5), (1, 2), (1, 5)}
    assert rank(a | b, g | {edge(*p) for p in o}) == 3
    f = {(0, 5), (1, 2)}

    def clash(p, q):
        return p[0] == q[0] and edge(p[1], q[1]) in g

    demands = [(a, y) for y in maxima(b, g)]
    tests = set()
    for x, y in demands:
        h = len(matching(f & set(product(x, y))))
        goal = h + int(h < 2)
        assert goal == 2
        local = {frozenset(product(u, v)) for u, v in product(powers(x), powers(y))
                 if len(u)+len(v) == len(x)+len(y)-goal+1}
        for row in powers(list(product(x, y))):
            assert all(row & q for q in local) == (len(matching(row)) >= goal)
        tests.update(local)
    rounds, released = closure(tests, f, o, clash)
    k = {(0, 3), (1, 5)}
    assert all(q & k for q in set.union(*rounds))
    out = (f-released) | k
    assert not any(clash(p, q) for p, q in combinations(out, 2))
    assert all(q & out for q in tests)
    assert rank(a | b, g | {edge(*p) for p in out}) == 3
    print("plateau improved,", len(tests), "distinct threshold tests")


if __name__ == "__main__":
    plateau()
    cycle(5)
    cycle(7)
