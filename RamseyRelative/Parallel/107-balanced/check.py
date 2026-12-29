"""Independent controls for the eleven sites, actual graphs and degree count."""
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

LABELS = "0123456789X"
ROWS = dict(zip(LABELS, ("B-", "U-", "AR", "WC", "-T", "AD", "AT", "BD", "UC", "BC", "WD")))
NEIGH = dict(zip(LABELS, map(set, ("356X", "3469X", "349X", "0127", "1258", "049",
                                 "017", "368", "47X", "125", "0128"))))
REQUESTS = {
    "LU": "012 0127 1257 0128",
    "RR": "1258 2568",
    "LW": "3469 3689",
    "RT": "3568 0479 34X 346X 356X 349X 369X 469X 479X",
    "both": "3469X",
}
PLAN = {f: choice for choice, line in REQUESTS.items() for f in line.split()}


def sites():
    for i in LABELS:
        assert i not in NEIGH[i]
        for j in NEIGH[i]:
            assert i in NEIGH[j] and NEIGH[i].isdisjoint(NEIGH[j])
            assert all(a != b for a, b in zip(ROWS[i], ROWS[j]))
    counts, needed, blocked = Counter(), set(), set()
    for mask in range(1 << 11):
        f = "".join(c for i, c in enumerate(LABELS) if (mask >> i) & 1)
        if any(set(f) & NEIGH[c] for c in f):
            continue
        counts[len(f)] += 1
        l, r = ({ROWS[c][i] for c in f} for i in range(2))
        demand = len(f) - 1 - bool(l & set("AB")) - bool(r & set("CD"))
        if demand <= 0:
            continue
        needed.add(f)
        common = ("U" in l and "R" in r) or ("W" in l and "T" in r)
        if demand > int(common and (set("AB") <= l or set("CD") <= r)):
            blocked.add(f)
        plan = PLAN[f]
        assert demand == 1 + (plan == "both")
        if plan in ("LU", "LW", "both"):
            assert set("AB") <= l
        if plan in ("RR", "RT", "both"):
            assert set("CD") <= r
        if plan == "LU":
            assert "U" in l and "R" in r and "1" in f
        if plan == "RR":
            assert "U" in l and "R" in r and "8" in f
        if plan == "LW":
            assert "W" in l and "T" in r
        if plan == "RT":
            assert "T" in r and ("W" in l or "4" in f)
        if plan == "both":
            assert "T" in r and "W" in l and "4" in f
    assert counts == dict(enumerate([1, 11, 35, 40, 15, 1]))
    assert needed == PLAN.keys() and blocked == {"0479", "3469X"}
    print("2048 masks, independent by size", list(counts[i] for i in range(6)))
    print("extra requests", len(needed), "require site 4 protection", sorted(blocked))


def graph_check(g):
    for v, row in g.items():
        assert v not in row
        for w in row:
            assert v in g[w] and row.isdisjoint(g[w])


def independent(g, s):
    return all(not g[v] & s for v in s)


def alpha(g):
    # Include or exclude one vertex, independently of the proof's refills.
    def visit(s):
        if not s:
            return 0
        v = max(s, key=lambda x: len(g[x] & s))
        if not g[v] & s:
            return len(s)
        t = s - {v}
        return max(visit(t), 1 + visit(t - g[v]))
    return visit(set(g))


def expose(n, step, anchors, z, w):
    g = {i: {(i + sign * d) % n for sign in (-1, 1) for d in (1, step)} for i in range(n)}
    graph_check(g)
    p = alpha(g)
    a, b = g[0] - {1}, g[1] - {0}
    e = set(range(2, n))
    t = e - a - b
    assert len(anchors) == p - 1 and anchors <= t and independent(g, anchors)
    assert {z, w} <= a | b
    u, h = g[z] & t, g[w] & t
    assert not u & h
    return g, p, anchors, a, b, u, h


def example(first, second, matching=None):
    g, p, anchors, a, b, u, w = first
    h, q, other, c, d, r, t = second
    rows = dict(zip("ABUWCDRT-", [a, b, u, w, c, d, r, t, set()]))
    variant = matching is not None
    if not variant:
        assert first == second
        matching = {i: i for i in anchors}
    assert matching.keys() == anchors and set(matching.values()) <= other
    assert len(set(matching.values())) == len(anchors)
    assert all((i in w) == (j in t) for i, j in matching.items())
    ext = (set(g) - {0, 1}, set(h) - {0, 1})
    out = {v: set() for v in LABELS}
    out.update({(j, i): set() for j in range(2) for i in ext[j]})
    out.update({(2, i): set() for i in anchors})

    def join(x, y):
        out[x].add(y)
        out[y].add(x)

    for j, block in enumerate((g, h)):
        for i in ext[j]:
            for v in block[i] & ext[j]:
                join((j, i), (j, v))
    for i, j in matching.items():
        join((0, i), (1, j))
        for v in g[i] & ext[0]:
            join((2, i), (0, v))
        for v in h[j] & ext[1]:
            join((2, i), (1, v))
        if j in t:
            join((2, i), "4")
        if variant and i in u:
            join((2, i), "1")
    for site, adj in NEIGH.items():
        for neighbor in adj:
            join(site, neighbor)
        for j, label in enumerate(ROWS[site]):
            row = rows[label]
            if variant and site == "8" and j == 0:
                row = {x for x, y in matching.items() if y in r}
            for i in row:
                join(site, (j, i))
    graph_check(out)
    assert len(out) == len(g) + len(h) + p + 6
    core = set("59X8")
    assert all(out[i] & core == {j} for i, j in zip("59X8", "958X"))
    clear = {(1, i) for i in other} | {(2, i) for i in anchors} | {"3"}
    assert independent(out, clear) and all(not out[v] & core for v in clear)
    assert len(clear) == p + q - 1
    # Verify the restoration conditions from Reuse.md on each output.
    ls, ds = [[out[v] - core for v in pair] for pair in ("89", "X5")]
    rr = [{(1, y) for y in t} | {(2, x) for x, y in matching.items() if y in t}] * 2
    ss = [{(1, y) for y in r} | {"3"} | {(0, x) for x in extra} for extra in (a, set())]
    assert out["4"] & core == set("85") and out["2"] & core == set("X9")
    assert "2" in out["4"]
    for i in (0, 1):
        parts = [ls[i], ds[i], rr[i], ss[i]]
        assert sum(map(len, parts)) == len(set.union(*parts))
        assert all(independent(out, part) for part in parts)
        assert not rr[i] & ds[1-i] and not ss[i] & ls[1-i]
        assert rr[i] & clear == rr[1-i] & clear and ss[i] & clear == ss[1-i] & clear
        for special, row in [("4", rr[i]), ("2", ss[i])]:
            assert special in ls[i] | ds[i]
            assert out[special] - core <= ls[i] | ds[i] | row
    aout = alpha(out)
    assert aout == p + q + 1
    print("inputs", len(g), len(h), "output", len(out), aout, "clear anchors", len(clear))


def degree_control():
    # The projected large-clique charge in Count.md.
    charges = []
    for k in range(5, 10):
        d = k*k//4
        c = (k*(k-1)*(k-2) + d-1)//d
        charges.append(k-1 + c + max(0, 7-k))
    assert charges == [16, 20, 24, 28, 34]
    print("large clique charges", charges)
    # Enumerate the r >= 3 excess partitions for eleven anchors.
    cases = []
    for n in range(49, 52):
        for t in range(3):
            for excess in ((), (1,), (2,), (1, 1), (3,), (1, 2), (1, 1, 1)):
                r = [1] * t + [2] * (n - t - len(excess)) + [2+x for x in excess]
                if sum(r) <= 99 and sum(x*(x-1)//2 for x in r) >= 55:
                    cases.append((n, t, excess))
    assert cases == [(49, 2, (3,))]
    print("before repeated pairs", cases)


def seed66():
    s = (Path(__file__).parent / "kolodyazhny66.g6").read_text().strip()
    assert s[:4] == "~?@A" and len(s) == 362 and all(63 <= ord(c) <= 126 for c in s)
    bits = "".join(f"{ord(c)-63:06b}" for c in s[4:])
    g = {i: set() for i in range(66)}
    for j in g:
        for i in range(j):
            if bits[j*(j-1)//2+i] == "1":
                g[i].add(j)
                g[j].add(i)
    graph_check(g)
    assert sum(map(len, g.values())) == 840
    # Branch over independent choices. A partition into cliques bounds
    # the size of each continuation, including the last partial clique.
    def count(available, need):
        if need == 0:
            assert not available
            return 1
        todo = available.copy()
        order = []
        blocks = 0
        while todo:
            blocks += 1
            options = todo.copy()
            while options:
                v = min(options)
                order.append((v, blocks))
                todo.remove(v)
                options &= g[v]
        result = 0
        while order:
            v, bound = order.pop()
            if bound < need:
                break
            available.remove(v)
            result += count(available - g[v], need-1)
        return result
    tops = count(set(g), 13)
    assert tops == 69092
    print("order 66, edges 420, independence 13, tops", tops)


if __name__ == "__main__":
    sites()
    small = expose(8, 4, {3, 6}, 4, 5)
    large = expose(13, 5, {3, 7, 10}, 5, 6)
    example(small, small)
    example(large, large)
    example(small, large, {3: 3, 6: 7})
    degree_control()
    seed66()
