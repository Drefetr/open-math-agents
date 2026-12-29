"""Standard library replay for 90. All graphs are finite, simple and undirected."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("run without -O")

DIGITS = "0123456789A"
SIX = ("125", "034", "03", "12", "15", "04")
CROSS = ((0, 3), (1, 2), (2, 0), (3, 1))
ELEVEN = ("478", "3489A", "489", "167", "0126", "6A",
          "3459", "039", "012", "1267", "15")
PORTS = ("Sd", "ss", "cS", "cR", "dR", "dd", "Sc", "dS", "Rc", "Rd", "cc")


def graph(n):
    return [set() for _ in range(n)]


def join(g, a, b):
    assert a != b and a not in g[b] and b not in g[a]
    g[a].add(b)
    g[b].add(a)


def build(n, edges):
    g = graph(n)
    for a, b in edges:
        join(g, a, b)
    return g


def add(g, row):
    i = len(g)
    g.append(set())
    for j in row:
        join(g, i, j)
    return i


def install(g, table, rows):
    assert len(table) == len(rows)
    ids = [add(g, row) for row in rows]
    for i, line in enumerate(table):
        for ch in line:
            j = DIGITS.index(ch)
            assert j != i and DIGITS[i] in table[j]
            if i < j:
                join(g, ids[i], ids[j])
    return ids


def triangle_free(g):
    for v, row in enumerate(g):
        assert v not in row
        for w in row:
            assert v in g[w] and not row & g[w]


def free(g, s):
    return all(not (g[i] & s) for i in s)


def subsets(g):
    """Direct test of every bit mask."""
    for m in range(1 << len(g)):
        s = {i for i in range(len(g)) if m >> i & 1}
        if free(g, s):
            yield s


def polynomial(g):
    """Independent include/exclude recursion, counting by size."""
    triangle_free(g)
    hist = [0] * (len(g) + 1)

    def visit(pool, k):
        if not pool:
            hist[k] += 1
            return
        i = max(pool, key=lambda j: len(g[j] & pool))
        rest = pool - {i}
        visit(rest, k)
        visit(rest - g[i], k + 1)

    visit(set(range(len(g))), 0)
    while not hist[-1]:
        hist.pop()
    return hist


def independent_sites(table, copies=1):
    g = []
    for _ in range(copies):
        install(g, table, [set()] * len(table))
    if copies == 2:
        for u, v in CROSS:
            join(g, u, 6 + v)
    family = list(subsets(g))
    hist = polynomial(g)
    assert hist == [sum(len(s) == j for s in family) for j in range(len(hist))]
    return g, family, hist


def old_ports():
    g, family, hist = independent_sites(SIX, 2)
    assert hist == [1, 12, 48, 80, 56, 12]
    print("two sixes", hist)
    # Literal graph induced by r,s,u0,v0,u1,v1 in J+.
    extra = build(6, [(0, 1), (2, 3), (4, 5), (0, 2), (1, 3), (1, 4), (0, 5)])
    # A token r or s means that the old vertex itself is absent.
    need = ("Rrsx", "Srsy", "Lr", "Ds", "Ls", "Dr")
    right = ("R", "S", "Lyr", "Dxs", "Lr", "Ds",
             "R", "S", "Lys", "Dxr", "Ls", "Dr")
    right = [set(x) for x in right]
    for a, b in product(("ab", "ba"), ("cd", "dc")):
        # abcd is the path. x,y stand for X_R,X_S.
        left = a + "yx" + a + b + "yx" + b
        # Check the hypotheses needed for each actual site edge.
        for i, row in enumerate(g):
            assert len(right[i] & set("LD")) <= 1
            assert not (set(left[i]) & set("xy") and right[i] & set("RS"))
            for j in row:
                u, v = left[i], left[j]
                assert u != v
                assert u in "xy" or v in "xy" or abs(ord(u) - ord(v)) == 1
                assert not right[i] & right[j]
        forced = []
        for s in family:
            labels = {left[i] for i in s} & set("abcd")
            tokens = set().union(*(right[i] for i in s))
            # Only one of r,s can be inserted, hence at most one redirect.
            gain = max(len(t) for t in subsets(extra)
                       if all(set(need[j]) <= tokens for j in t))
            pairs = {"".join(pair) for pair in combinations(sorted(labels), 2)}
            disjoint = bool(pairs & {"ac", "ad", "bc", "bd"})
            path = bool(pairs & {"ac", "ad", "bd"})
            assert len(s) <= gain + bool(labels) + disjoint
            if len(s) > gain + bool(labels) + path:
                assert labels == set("bc") and len(s) == gain + 2
                forced.append("/".join("".join(str(i - off) for i in sorted(s)
                                               if off <= i < off + 6)
                                       for off in (0, 6)))
        assert len(forced) == (17 if (a == "ab") == (b == "cd") else 16)
        print(a, b, len(forced), *sorted(forced, key=lambda x: (len(x), x)))


def new_ports():
    g, family, hist = independent_sites(ELEVEN)
    assert hist == [1, 11, 37, 48, 22, 2]
    print("eleven", hist)
    # On each side s is a subset of S. Only site 1 may see matched
    # anchors in both columns, and its two small traces must be separated.
    for i, row in enumerate(g):
        if all(x in "RSs" for x in PORTS[i]):
            assert i == 1
        for j in row:
            assert all(x.upper() != y.upper() for x, y in zip(PORTS[i], PORTS[j]))
    counts = [0, 0, 0]
    for s in family:
        cols = [{PORTS[i][j] for i in s} for j in (0, 1)]
        need = len(s) - 1 - sum(bool(col & set("cd")) for col in cols)
        counts[max(0, need)] += 1
        if need == 1:
            assert any(set("cd") <= a and
                       ("R" in a & b or (a & set("Ss") and "S" in b))
                       for a, b in (cols, cols[::-1]))
        if need == 2:
            assert all(set("cdR") <= col for col in cols)
    assert counts == [95, 24, 2]
    print("basic, single, joint", counts)


def match(g, pairs):
    fs = {}
    for x, y in pairs:
        row = g[x] | g[y]
        join(g, x, y)
        fs[x] = add(g, row)
    return fs


def report(name, g, n, alpha):
    h = polynomial(g)
    assert len(g) == n and len(h) == alpha + 1
    print(name, "n", n, "alpha", alpha, "sets", sum(h))


def path_control(repair):
    # C7 = 0-1-2-3-6-4-5-0. J is C8 with antipodes.
    p = build(7, [(0, 1), (1, 2), (2, 3), (3, 6), (4, 5), (4, 6), (0, 5)])
    j = build(8, [(i, (i + 1) % 8) for i in range(8)] + [(i, i+4) for i in range(4)])
    assert len(polynomial(p)) == len(polynomial(j)) == 4
    assert [s for s in subsets(p) if len(s) == 2 and not s & (p[1] | p[2])] == [{5, 6}]
    if repair:
        p[1].remove(2)
        p[2].remove(1)
        join(p, 1, 6)
        join(p, 2, 5)
        assert len(polynomial(p)) == 4
    # Labels 4..6 for the left and 2..7 for the right become consecutive.
    vs = [(p, i) for i in range(4, 7)] + [(j, i) for i in range(2, 8)]
    g = [{k for k, (h, v) in enumerate(vs) if h is block and v in block[i]}
         for block, i in vs]
    old = lambda block, i: {k for k, (h, v) in enumerate(vs) if h is block and v in block[i]}
    l, d = old(j, 0), old(j, 1)
    R, S = old(j, 4) - l - d, old(j, 5) - l - d
    assert R == {4} and S == {7}
    r = add(g, R)
    s = add(g, S | {r})
    match(g, [(0, 4)])
    copies = []
    for i, (a, b) in enumerate(((0, 1), (3, 2))):
        A, B = old(p, a), old(p, b)
        L, D = l | {s if i else r}, d | {r if i else s}
        copies.append(install(g, SIX, [A | R, B | S, L, D | {0}, A | L, B | D]))
    for u, v in CROSS:
        join(g, copies[0][u], copies[1][v])
    report("C7 repaired" if repair else "C7 original", g, 24, 7 if repair else 8)


def joint_control(swap):
    # Edge cd = 01, witnesses 2,3. The two enlarged rows
    # contain 4,5 and 6,7. Their forced contacts are 4 and 6.
    J = build(10, [(0, 1), (0, 2), (1, 3), (2, 4), (3, 6), (5, 8), (7, 9)])
    assert len(polynomial(J)) == 6
    I, R, S, small = set(range(4, 8)), {4, 5}, {6, 7}, {6}
    tops = [s for s in subsets(J) if len(s) == 4 and not s & (J[0] | J[1])]
    assert I in tops and all(s & R and s & small for s in tops)
    assert {x for x in R if any(s & R == {x} for s in tops)} == {4}
    row = dict(c={2}, d={3}, R=R, S=S, s=small)
    def idx(i, side):
        return i - 2 + 8 * side
    g = [{idx(v, side) for v in J[i] if v >= 2}
         for side in range(2) for i in range(2, 10)]
    pi = [5, 4, 7, 6] if swap else [4, 5, 7, 6]
    pairs = [(idx(i, 0), idx(v, 1)) for i, v in enumerate(pi, 4)]
    match(g, pairs)
    install(g, ELEVEN, [{idx(i, side) for side, port in enumerate(word)
                         for i in row[port]} for word in PORTS])
    report("permuted" if swap else "collision", g, 31, 11 if swap else 12)


if __name__ == "__main__":
    old_ports()
    new_ports()
    for flag in (False, True):
        path_control(flag)
        joint_control(flag)
