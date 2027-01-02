"""Structural tests for PooledJoins, no Ramsey-order enumeration."""
from fractions import Fraction
from itertools import product, permutations, combinations
from shared_relay_loss import edge, forbidden, induced, safe, subsets


def array_ok(a):
    for rows in subsets(range(len(a))):
        for marks in product(range(2), repeat=len(rows)):
            hits = {j for i, z in zip(sorted(rows), marks)
                    for j, c in enumerate(a[i]) if c == z}
            if len(hits) < len(rows):
                return False
    return True


def physical():
    array = [[0, 0, 1], [0, 1, 0]]
    assert array_ok(array)
    assert not array_ok([[0, 1], [0, 1]])
    g = {}
    sources = [list(range(5)), list(range(5, 10))]
    targets = [[10+2*j, 11+2*j] for j in range(3)]
    pivots = set(range(20, 25))
    for i, link in enumerate(sources+targets):
        for v, w in zip(link, link[1:]+link[:1]):
            edge(g, v, w)
            edge(g, v, 20+i)
    h = induced(g, pivots)
    for i, link in enumerate(sources):
        for v, colour in zip(link, [0, 1, 0, 1, None]):
            for j, B in enumerate(targets):
                if array[i][j] == colour:
                    for w in B:
                        edge(h, v, w)
    old, new = forbidden(g), forbidden(h)
    for S in subsets(h):
        if safe(new, S):
            assert any(safe(old, S | set(P)) for P in combinations(pivots, 2))


def switch():
    # One level for a path link, including its spare tip.
    g = {}
    U = set("abcz")
    for uv in ("ab", "bc", "az", "bz", "cz", "ap", "bp", "cp",
               "lr", "l0", "r1"):
        edge(g, *uv)
    base = U | {"p"}
    paths = []
    for i, e in enumerate([set("ab"), set("bc")]):
        for v in U-e:
            a, b = str(i)+v+"a", str(i)+v+"b"
            edge(g, str(i), a)
            edge(g, a, b)
            edge(g, b, v)
            paths.append((str(i), a, b, v))
    F = forbidden(g)
    assert all(frozenset([a, b]) in F for _, a, b, _ in paths)
    for S in subsets(base):
        if not safe(F, S):
            continue
        options = set("lr01")
        exact = max(len(D)+sum(o not in D or v not in S for o, _, _, v in paths)
                    for D in subsets(options) if safe(F, D | S))
        assert exact == 5+int(S & U <= set("ab") or S & U <= set("bc"))
    for e in [set("ab"), set("bc")]:
        assert safe(forbidden(induced(g, {"p"})), e)


def joint():
    # Five elementary reductions conflict via their source pivots only.
    g, jobs = {}, []
    for i in range(5):
        edge(g, i, (i+1) % 5)
        a, b, q = 10+i, 20+i, 30+i
        edge(g, i, a)
        edge(g, q, b)
        jobs.append(({i, q}, (a, b)))
    F = forbidden(g)
    for i in range(5):
        chosen = [jobs[i], jobs[(i+2) % 5]]
        h = induced(g, set.union(*(P for P, _ in chosen)))
        for _, pair in chosen:
            edge(h, *pair)
        out = forbidden(h)
        # Verify the local test on every trace at the two jobs.
        ports = {x for _, pair in chosen for x in pair}
        for T in subsets(ports):
            if safe(out, T):
                assert any(safe(F, T | set(R))
                           for R in product(*(P for P, _ in chosen)))


def prices():
    # Random-order marginals, with common and partly shared physical costs.
    bills = [{i, i+5, 10, 11+i % 2} for i in range(5)]
    ranks = [1, 2, 3, 2, 1]
    counts = [0]*5
    total = n = 0
    for order in permutations(range(5)):
        I = {i for i in range(5) if order[i] < min(order[i-1], order[(i+1) % 5])}
        assert all((i+1) % 5 not in I for i in I)
        for i in I:
            counts[i] += 1
        total += 4*sum(ranks[i] for i in I)-len(set.union(*(bills[i] for i in I)))
        n += 1
    p = [Fraction(k, n) for k in counts]
    assert all(3*x == 1 for x in p)
    z = [sum(p[i] for i in range(5) if x in bills[i]) for x in range(13)]
    gross = 4*sum(x*y for x, y in zip(p, ranks))
    assert Fraction(total, n) >= gross-sum(min(1, q) for q in z) > gross-sum(z)


if __name__ == "__main__":
    physical()
    switch()
    joint()
    prices()
    print("Pooled returns, switches, simultaneous repairs and union pricing passed.")
