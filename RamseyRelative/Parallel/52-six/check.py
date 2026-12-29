"""Positive controls for TwoCopies.md. Python standard library only."""
from collections import Counter
from itertools import combinations, product


def check(test, detail):
    if not test:
        raise ValueError(detail)


def graph(labels, edges):
    adj = {v: set() for v in labels}
    for u, v in edges:
        check(u != v, ("loop", u))
        adj[u].add(v)
        adj[v].add(u)
    for u in adj:
        for v in adj[u]:
            check(not adj[u] & adj[v], ("triangle", u, v, adj[u] & adj[v]))
    return adj


# Literal local graph. Digits are mixed vertices, F and G the two special sites.
LOCAL = "ABCDEabcde123FG"
EDGES = [(u, v) for u, row in zip("ABCDE", ("abe", "abe", "cde", "cde", "abcd"))
         for v in row] + [("F", v) for v in "ABcd1G"] + [("G", v) for v in "CDab2"]


def direct():
    # Try every 15-bit word. A selected digit needs BOTH copies of its label.
    g = graph(LOCAL, EDGES)
    pairs = [(1 << LOCAL.index(u)) | (1 << LOCAL.index(v))
             for u in g for v in g[u] if u < v]
    table = [[0] * 32 for _ in range(32)]
    extensions = [[x for x in range(32) if x & m == m] for m in range(32)]
    count = 0
    for z in range(1 << 15):
        if any(z & p == p for p in pairs):
            continue
        count += 1
        both = (z >> 10) & 7
        need_left, need_right = (z & 31) | both, ((z >> 5) & 31) | both
        for r, s in product(extensions[need_left], extensions[need_right]):
            table[r][s] = max(table[r][s], z.bit_count())
    print(f"local vertices={len(g)} edges={len(pairs)} subsets={1<<15} independent={count}")
    return table


def labels(mask):
    return {i + 1 for i in range(5) if mask >> i & 1}


def allowed(r):
    return len(r) - int(len(r) >= 4 or r == {2, 4, 5})


def by_rectangles(r, s):
    # Independent calculation from the missing rectangles. For each choice
    # of special site, take all eligible digits and the best pure subset.
    a, b, c = {1, 2}, {3, 4}, {5}
    options = [(set(), set(), set()), (a, b, {1}), (b, a, {2})]
    values = []
    for x, y, z in options:
        u, v = r - x, s - y
        pure = max(len(u), len(v), len(u & a) + len(v & b),
                   len(u & b) + len(v & a), len(u & c) + len(v & c))
        values.append(pure + len((r & s & {1, 2, 3}) - z) + len(z))
    return max(values)


def profiles():
    table = direct()
    slacks = Counter()
    for i, j in product(range(32), repeat=2):
        r, s = labels(i), labels(j)
        value = table[i][j]
        check(value == by_rectangles(r, s), (i, j, value, "disagree"))
        slack = 1 + allowed(r) + allowed(s) - value
        check(slack >= 0, (i, j, value, "excess"))
        slacks[slack] += 1
    print(f"profiles={sum(slacks.values())} slack_counts={sorted(slacks.items())}")
    for row in table:
        print("".join(map(str, row)))


def census(adj):
    # All subsets by cardinality up to and including the first empty layer.
    counts = []
    maxima = []
    for size in range(len(adj) + 1):
        found = [frozenset(a) for a in combinations(adj, size)
                 if all(v not in adj[u] for u, v in combinations(a, 2))]
        if not found:
            break
        counts.append(len(found))
        maxima = found
    print(f"order={len(adj)} edges={sum(map(len, adj.values())) // 2} "
          f"alpha={len(maxima[0])} counts={counts}")
    return maxima


def example():
    base = graph("ABCDEuvx", [(w, z) for w in "uv" for z in "ACx"] + [("x", "E")])
    maxima = census(base)
    check(set(maxima) == {frozenset(s) for s in ("ABCDE", "BDEuv", "ABCDx")}, maxima)
    vertices = LOCAL + "hjktwyZ"
    # Corresponding centre pairs h,j and t,w. Anchors k,y. Matching site Z.
    edges = list(EDGES)
    for tr in (dict(zip("ABCDEuvx", "ABCDEhjk")), dict(zip("ABCDEuvx", "abcdetwy"))):
        edges += [(tr[u], tr[v]) for u in base for v in base[u] if u < v]
        for digit, leaf in zip("123", "ABC"):
            edges += [(digit, tr[v]) for v in base[leaf]]
        edges += [("Z", tr[v]) for v in base["x"]]
    edges.append(("k", "y"))
    assembled = graph(vertices, edges)
    tops = census(assembled)
    check(len(assembled) == 2 * len(base) + 6 and len(tops[0]) == 9, "example")
    check(any("Z" in t for t in tops), "no maximum with the matching site")


if __name__ == "__main__":
    profiles()
    example()
