"""Two exact checks of the 52-vertex graph. Python 3.10+, standard library."""
from itertools import combinations
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("inconsistent Ramsey certificate")


def ordered(raw):
    # Decode the upper triangle in column order. Count ALL independent sets
    # by appending their largest vertex, recording even the empty prefix.
    n = raw[0] - 63
    require(n == 52)
    digits = "".join(format(c - 63, "06b") for c in raw[1:])
    require(len(digits) == n * (n - 1) // 2)
    adj = [0] * n
    k = 0
    for j in range(n):
        for i in range(j):
            if digits[k] == "1":
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    require(sum(row.bit_count() for row in adj) == 2 * 283)
    for u, v in combinations(range(n), 2):
        if adj[u] & (1 << v):
            require(adj[u] & adj[v] == 0)
    counts = [0] * (n + 1)

    def visit(available, size):
        counts[size] += 1
        while available:
            bit = available & -available
            available ^= bit
            visit(available & ~adj[bit.bit_length() - 1], size + 1)

    visit((1 << n) - 1, 0)
    require(counts[11] > 0 and not any(counts[12:]))
    print("independent sets, sizes 0..12", counts[:13])
    return counts[11]


def maximal(raw):
    # Independent decoding by graph6 bit offsets. Work with sets of
    # non-neighbours and enumerate only maximal cliques of the complement.
    require(raw[:1] == b"s" and len(raw) == 222)
    vertices = set(range(52))

    def edge(u, v):
        i, j = sorted((u, v))
        block, offset = divmod(j * (j - 1) // 2 + i, 6)
        return ((raw[1 + block] - 63) >> (5 - offset)) & 1

    for x, y, z in combinations(vertices, 3):
        require(edge(x, y) + edge(y, z) + edge(z, x) <= 2)
    link = {x: {y for y in vertices - {x} if not edge(x, y)}
            for x in vertices}
    require(sorted(map(len, link.values())) == [40] * 46 + [41] * 6)
    counts = [0] * 53

    def bron_kerbosch(p, x, size):
        if not (p or x):
            counts[size] += 1
            return
        pivot = max(p | x, key=lambda u: len(p & link[u]))
        for v in p - link[pivot]:
            bron_kerbosch(p & link[v], x & link[v], size + 1)
            p.remove(v)
            x.add(v)

    bron_kerbosch(vertices.copy(), set(), 0)
    require(counts[11] > 0 and sum(counts[12:]) == 0)
    print("maximal independent sets, sizes 0..12", counts[:13])
    return counts[11]


if __name__ == "__main__":
    graph = Path(__file__).with_name("kolodyazhny52.g6").read_bytes().strip()
    require(all(63 <= byte <= 126 for byte in graph))
    require(ordered(graph) == maximal(graph))
    print("both checks passed, triangle-free on 52 vertices with alpha = 11")
