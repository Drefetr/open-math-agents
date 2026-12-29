"""Small regression tests only. Neither comparison nor Lean needs this program."""
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def graph(n, edges):
    rows = [0] * n
    for x, y in edges:
        rows[x] |= 1 << y
        rows[y] |= 1 << x
    return rows


def safe(rows, domain, chosen):
    """Direct definition using the induced graph, without any cover logic."""
    for x, y in combinations(bits(chosen), 2):
        if rows[x] >> y & 1:
            tips = rows[x] & rows[y]
            if not tips & domain or tips & chosen:
                return False
    return True


def obligations(rows, full, d):
    # Find forced vertices directly from the two types of obstruction.
    f = 0
    for v in bits(full ^ d):
        contacts = rows[v] & d
        if any(not (rows[v] & rows[x]) or rows[x] & contacts
               for x in bits(contacts)):
            f |= 1 << v
    p = full ^ d ^ f
    links = []
    for u, v in combinations(bits(p), 2):
        common = rows[u] & rows[v]
        if rows[u] >> v & 1 and common & d:
            links.append(((1 << u) | (1 << v), common & p))
    return f, p, links


def optimize(f, p, links):
    # Split links into those losing their tips and those covered at an endpoint.
    best = p.bit_count()
    for b in range(1 << len(links)):
        w = 0
        remaining = []
        for i, (edge, tips) in enumerate(links):
            if b >> i & 1:
                w |= tips
            else:
                remaining.append(edge)
        for c in subsets(p ^ w):
            if all(edge & (w | c) for edge in remaining):
                best = min(best, (w | c).bit_count())
    return f.bit_count() + best


def check(rows, d, expected=None):
    full = (1 << len(rows)) - 1
    assert safe(rows, full, d)
    f, p, links = obligations(rows, full, d)
    best = len(rows)
    cases = 0
    for x in subsets(full ^ d):
        r = full ^ d ^ x
        direct = all(not safe(rows, r, a) or safe(rows, full, d | a)
                     for a in subsets(r))
        hit = not (f & r) and all(e & x or not (tips & r) for e, tips in links)
        assert direct == hit, (rows, d, x)
        if direct:
            best = min(best, x.bit_count())
        cases += 1
    if expected is None:
        assert best == optimize(f, p, links), (rows, d, best)
    else:
        assert best == expected, (d, best)
    return cases


def main():
    totals = [0, 0, 0]
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        full = (1 << n) - 1
        for mask in range(1 << len(edges)):
            rows = graph(n, (edges[i] for i in bits(mask)))
            totals[0] += 1
            for d in range(1, full + 1):
                if safe(rows, full, d):
                    totals[1] += 1
                    totals[2] += check(rows, d)
    print("Graphs, nonempty safe sets, erasure tests", *totals)
    for t in (3, 4, 5):
        parts = [0] * 3 + [1] * t + [2] * t
        rows = graph(len(parts), ((i, j) for i, j in combinations(range(len(parts)), 2)
                                  if parts[i] != parts[j]))
        for j in (1, 2, 3):
            check(rows, (1 << j) - 1, 3 - j)
        check(rows, 1 | (1 << 3), t)
        print("K(3,t,t) with t =", t, "passed four direct minima")


if __name__ == "__main__":
    main()
