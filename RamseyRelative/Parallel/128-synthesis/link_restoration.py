"""Small physical checks for LinkRestoration. No order search."""
from itertools import combinations, product
from shared_relay_loss import edge, forbidden, induced, safe, subsets


def rank(g):
    f = forbidden(g)
    return max(len(s) for s in subsets(g) if safe(f, s))


def check(g, D, names, payments, sources):
    old = forbidden(g)
    W = set(g)-D
    U = set(names)
    rows, bare = {}, {}
    for x, picked in names.items():
        owners = {x} | set(picked.values())
        assert all(not g[q] & U for q in picked.values())
        for p in sources:
            if x in g[p] and p not in picked:
                assert frozenset([p, x]) not in old
        rows[x] = (W-payments[x]) & set.union(*(g[z] for z in owners))
        assert safe(old, rows[x])
        bare[x] = {w for w in rows[x] if any(frozenset([w, z]) in old for z in owners)}
        assert all(not g[w] & rows[x] for w in bare[x])
    conflicts = set()
    for x, y in combinations(U, 2):
        if x not in g[y]:
            continue
        J = rows[x] & rows[y]
        both = any(p in g[x] & g[y] and p not in names[x] and p not in names[y]
                   for p in sources)
        if (any(g[z] & J for z in J) or J & (bare[x] | bare[y])
                or (J and (both or frozenset([x, y]) in old))):
            conflicts.add(frozenset([x, y]))
    return conflicts, rows


def install(g, D, names, payments, sources, I):
    F, rows = check(g, D, names, payments, sources)
    assert safe(F, I)
    lost = set().union(*(payments[x] for x in I))
    h = induced(g, (D-I) | lost)
    for x in I:
        for w in rows[x]-lost:
            edge(h, x, w)
    old, new = forbidden(g), forbidden(h)
    assert len(h) == len(g)-len(D)+len(I)-len(lost)
    for S in subsets(h):
        if not safe(new, S):
            continue
        returns = {next((names[x][p] for x in S & I if p in names[x]), p)
                   for p in sources}
        assert len(returns) == len(sources) and not S & returns
        assert safe(old, S | returns)
    return h


def shared_tip():
    g = {}
    U = set(range(5))
    p, w, t = 5, 6, 7
    edge(g, w, t)
    for x in U:
        edge(g, x, (x+1) % 5)
        edge(g, x, p)
        edge(g, x, w)
    for q in [8, 9]:
        for v in [p, w, q+2, q+4]:
            edge(g, q, v)
        edge(g, w, q+2)
    D = {p} | g[p]
    assert rank(g) == rank(induced(g, {p, 8, 9})) == 10
    payments = {x: set() for x in U}
    for colours in product([None, 8, 9], repeat=5):
        names = {x: ({} if colours[x] is None else {p: colours[x]}) for x in U}
        F, _ = check(g, D, names, payments, {p})
        assert F == {frozenset([i, i-1 if i else 4]) for i in U
                     if colours[i] == colours[i-1]}
        if colours == (None, 8, None, 8, 9):
            h = install(g, D, names, payments, {p}, U)
            assert rank(h) <= 9
    names = {x: {} for x in U}
    paid = {x: {w} for x in U}
    h = install(g, D, names, paid, {p}, U)
    assert len(h) == len(g)-4


    # Formula (5). Both bare points can serve one another, and the
    # three names on the rim each sample a uniform nonadjacent pair.
    trials = loss = 0
    for reserved in subsets({8, 9}):
        for starts in product(range(5), repeat=3):
            if not reserved and starts[1:] != (0, 0):
                continue
            names = {}
            for j, a in zip((None, 8, 9), starts):
                if j is None or j in reserved:
                    for x in (a, (a+2) % 5):
                        names[x] = {} if j is None else {p: j}
            for x in {8, 9}-reserved:
                if reserved:
                    names[x] = {p: min(reserved)}
            F, _ = check(g, D, names, {x: set() for x in names}, {p})
            assert not F
            weight = 25 if not reserved else 1
            loss += weight*(len(D)-len(names))
            trials += weight
    from fractions import Fraction
    expected = 1+2*Fraction(3, 4)+5*Fraction(3, 5)*Fraction(4, 5)**2
    assert Fraction(loss, trials) == expected

def two_returns():
    g = {}
    for pair in ("px", "py", "pq", "rx", "ry", "rs", "xy", "qa", "sb"):
        edge(g, *pair)
    names = {"x": {"p": "q", "r": "s"}, "y": {}}
    payments = {"x": set(), "y": set()}
    h = install(g, set("pqrsxy"), names, payments, set("pr"), set("xy"))
    assert rank(h)+2 <= rank(g)


if __name__ == "__main__":
    shared_tip()
    two_returns()
    print("Name conflicts, common tip, shared payment and two simultaneous returns passed.")
