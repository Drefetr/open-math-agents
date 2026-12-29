"""Arithmetic and Ramsey checks for Thirteen.md. Python 3.12."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path


def floors():
    # Integral Jensen bound and independent min-plus convolution over
    # all degree strings at each order (no convexity in the latter).
    table = [[0]]
    for r in range(1, 7):
        prev = table[-1]
        row = [0]
        for n in range(1, len(prev)+r+1):
            lo, hi = max(0, n-len(prev)), min(n-1, r)
            g = {d: d*d + prev[n-1-d] for d in range(lo, hi+1)}
            assert all(g[d-1]+g[d+1] >= 2*g[d] for d in range(lo+1, hi))

            def passes(e):
                d, b = divmod(2*e, n)
                return (n-b)*g[d]+(b and b*g[d+1]) <= n*e

            first = next((e for e in range((n*lo+1)//2, n*hi//2+1)
                          if passes(e)), None)
            sums = {0: 0}
            for _ in range(n):
                nxt = {}
                for v, x in sums.items():
                    for d, y in g.items():
                        nxt[v+d] = min(nxt.get(v+d, x+y), x+y)
                sums = nxt
            second = min((v//2 for v, x in sums.items()
                          if v % 2 == 0 and 2*x <= n*v), default=None)
            assert first == second
            if first is None:
                break
            row.append(first)
        table.append(row)
        print("edge floors", r, row)
    assert [len(v)-1 for v in table] == [0, 2, 5, 8, 13, 18, 23]
    return table


def rows(E):
    B = [[0], [3, 2], [9, 6, 5], [19, 13, 10, 9],
         [34, 24, 19, 15, 13], [45, 40, 31, 27, 21, 19]]
    for h in range(8, 14):
        s = 13-h
        best = F(0)
        for b, upper in enumerate(B[s]):
            for z in range(b, min(upper+1, len(E[s]))):
                # Maximum of the continuous piecewise linear bound.
                c = ((4*h-26)*z+4*E[s][z]+2*b+s*(upper-z)
                     - (s+1)*(s+2)*h)
                for H in [0, 5*h, max(0, min(5*h, F(-c, s))) if s else 0]:
                    v = (8+2*(27-h)*h+4*(upper+z)+4*h*b+6*(s-b)
                         + F(9, 10)*(H-h*b) - 2*max(0, F(c+s*H, s+4)))
                    best = max(best, v)
                # Independent integral check of every ell, H and excess.
                for ell in range(z, upper+1):
                    for H in range(5*h+1):
                        need = ((4*h-26)*z+4*E[s][z]+2*b+s*(ell-z+H)
                                - (s+1)*(s+2)*h)
                        base = 8+2*(27-h)*h+4*(ell+z)+4*h*b+6*(s-b)
                        gap = 5*(4748-255*(h-8))-40*base-36*(H-h*b)
                        for excess in range(H+1):
                            loss = max(2*excess, (need+8*excess+s+3)//(s+4))
                            assert gap+80*loss >= 60*excess
        assert 8*best <= 4748-255*(h-8)
        print("row", h, "upper", best)
    for d in range(8, 14):
        assert all(4+20*d+d*(len(E[14-d-j])-1)+32*j <= 290+16*(13-d)
                   for j in range(14-d))
    for b, z in [(10, 17), (11, 8), (12, 3), (13, 0)]:
        for k in range(b+1):
            charge = 2*z+(14-b)*(b-k)
            if b == 12 and k == 3:
                charge = 22
            assert 2*(b-9)*k-max(0, 16*k-2*charge) <= 2*k+8
    print("forward, pruning and reverse inequalities passed")


def supports():
    cap = [0, 2, 5, 8, 10, 12, 14]
    costs = [max(4+20*d+d*cap[14-d-j]+32*j for j in range(14-d))
             for d in range(8, 14)]
    assert [290+16*(13-d)-v for d, v in enumerate(costs, 8)] == [30, 24, 18, 10, 2, 0]
    assert max(v+8*d for d, v in enumerate(costs, 8)) == 404
    for n, ceiling in enumerate([53, 52, 50, 49, 48, 47], 66):
        rhs = []
        for b in range(14):
            for k in range(b+1):
                for g in range(14-b):
                    if b+g >= 8 and 4*n+16*k+8*g > 404:
                        continue
                    excess = 0
                    if b >= 10:
                        c = [17, 8, 3, 0][b-10]
                        excess = max(0, 16*k-4*c-2*(14-b)*b)
                    rhs.append(2*(b-5)*k+(8-g)*g-excess)
        w = max(rhs)
        assert (n*w-48)//(w+4*n-244) == ceiling
        print("order", n, "per exterior", w, "support ceiling", ceiling)


def graph():
    raw = Path(__file__).with_name("sixtysix.txt").read_bytes().strip()
    assert len(raw) == 362 and raw[:4] == b"~?@A"
    assert all(63 <= x <= 126 for x in raw)
    bits = "".join(format(x-63, "06b") for x in raw[4:])
    assert bits[2145:] == "000"
    links = [0]*66
    for j in range(66):
        for i in range(j):
            if bits[j*(j-1)//2+i] == "1":
                links[i] |= 1 << j
                links[j] |= 1 << i
    assert sum(row.bit_count() for row in links) == 840
    for i, x in enumerate(links):
        for j in range(i):
            if x >> j & 1:
                assert not x & links[j]
    counts = [0]*67

    def visit(left, k):
        counts[k] += 1
        while left:
            low = left & -left
            left -= low
            visit(left & ~links[low.bit_length()-1], k+1)

    visit((1 << 66)-1, 0)
    assert counts[13] > 0 and not any(counts[14:])

    # Parse graph6 afresh by sextets, then Bron-Kerbosch in complement.
    n = 0
    for digit in raw[1:4]:
        n = n*64+digit-63
    assert n == 66
    stream = ((digit-63) >> i & 1 for digit in raw[4:] for i in reversed(range(6)))
    edges = {(i, j) for j in range(n) for i in range(j) if next(stream)}
    assert len(edges) == 420 and not any(stream)
    assert all(not {(i, j), (i, k), (j, k)} <= edges
               for i, j, k in combinations(range(n), 3))
    vertices = set(range(n))
    comp = [{j for j in vertices-{i} if tuple(sorted((i, j))) not in edges}
            for i in range(n)]
    maximal = [0]*(n+1)

    def expand(p, x, k):
        if not (p | x):
            maximal[k] += 1
            return
        pivot = max(p | x, key=lambda u: len(comp[u] & p))
        for u in p-comp[pivot]:
            expand(p & comp[u], x & comp[u], k+1)
            p.remove(u)
            x.add(u)

    expand(vertices, set(), 0)
    assert maximal[13] == counts[13] and not any(maximal[14:])
    pairs = {(13, 24), (1, 25), (27, 38), (43, 46), (18, 49), (50, 58), (53, 60)}
    labels = {x for pair in pairs for x in pair} | {10, 12, 40, 41, 56, 57}
    assert len(labels) == 20 and edges & set(combinations(sorted(labels), 2)) == pairs
    print("66 vertices, 420 edges, alpha 13, maximum sets", counts[13])
    print("seven induced edges and six anchors verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows(floors())
    supports()
    graph()
