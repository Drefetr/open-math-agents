"""Local and physical checks for ShiftJoins, without a Ramsey search."""
from itertools import combinations, product
from shared_relay_loss import edge, forbidden, induced, safe, subsets

TABLE = ("222220", "020022", "220100", "001022", "220020",
         "022222", "220200", "020222", "222200")


def valid(a, b, c, d):
    sides = [(a, b), (c, d), (a, c), (b, d)]
    if "1" in (a, b, c, d):
        return all("1" not in s or "0" in s for s in sides)
    return "0" in (a, b, c, d) and ("2", "2") in sides


def table():
    for x, y in zip(TABLE, TABLE[1:]):
        for i in range(5):
            assert valid(x[i], x[i+1], y[i], y[i+1])
    for a, b, c, d in product("02", repeat=4):
        if valid(a, b, c, d):
            assert sum([a == b == "2", c == d == "2",
                        a == c == "0", b == d == "0"]) % 2 == 1


def digit(w, t, step):
    if t in w:
        return TABLE[step][w.index(t)+1]
    k = sum(z < t for z in w)
    return "2" if (k >= 3 if step % 2 else k <= 3) else "0"


def matrix(n):
    words = list(combinations(range(1, n+1), 4))
    edges = [(w[:-1], w[1:]) for w in combinations(range(1, n+1), 5)]
    rows = []
    for t in range(1, n+1):
        for step in range(8):
            rows.append({w: digit(w, t, step) for w in words})
        for w in words:
            assert digit(w, t, 8) == digit(w, t+1, 0)
    rows.append({w: "0" for w in words})
    assert set(rows[0].values()) == {"2"}
    for i, x in enumerate(rows):
        y = rows[i-1]
        for v, w in edges:
            assert valid(x[v], x[w], y[v], y[w])
    return rows, words, edges


def physical(n):
    rows, words, edges = matrix(n)
    A, B = set(range(len(rows))), set(words)
    g = {}
    ea = [(i, (i+1) % len(rows)) for i in A]
    for x, y in ea+edges:
        edge(g, x, y)
    for v in A:
        for tip in ("p", "left"):
            edge(g, v, tip)
    for v in B:
        for tip in ("q", "right"):
            edge(g, v, tip)
    isolated = {v for v in B if not g[v] & B}
    # Put a common tip on a two. Give each spoke its own support.
    x, y = 0, min(B-isolated)
    for v, tip in [(x, "sx"), (y, "sy")]:
        edge(g, v, "u")
        edge(g, v, tip)
        edge(g, "u", tip)
    old = forbidden(g)
    h = induced(g, {"p", "q"})
    assert h[x] & h[y] == {"u"} and rows[x][y] == "2"
    for i, w in product(A, B):
        if w in isolated or rows[i][w] != "0":
            edge(h, i, w)
    new = forbidden(h)  # Also checks four-clique exclusion.
    assert all(e in new for e in old if e <= h.keys())
    for i, w in product(A, B-isolated):
        if rows[i][w] == "1":
            assert frozenset([i, w]) in new
    for a, b in product(ea, edges+[(v,) for v in isolated]):
        points = a+b
        assert any(frozenset(s) in new for k in (2, 3)
                   for s in combinations(points, k))


def shared():
    # Two installations sharing their entire exterior. A single edge
    # on each side pulls back one rectangle from steps 2 and 3.
    g = {}
    for l, r, pivots in [("a", "b", "pq"), ("c", "d", "uv")]:
        edge(g, l, r)
        for z in pivots:
            edge(g, l, z)
            edge(g, r, z)
    out = induced(g, set("pquv"))
    for i, x in enumerate("ab"):
        for j, y in enumerate("cd"):
            if TABLE[2+i][2+j] != "0":
                edge(out, x, y)
    before, after = forbidden(g), forbidden(out)
    for s in subsets(out):
        if safe(after, s):
            assert any(safe(before, s | {x, y}) for x in "pu" for y in "qv")


if __name__ == "__main__":
    table()
    shared()
    for n in (5, 7, 9):
        physical(n)
    print("Mixed transitions, parity, all blocker pairs and external tips passed.")
