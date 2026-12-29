"""Two proofs for the 60-vertex graph and arithmetic controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path


def sixty():
    rows = Path(__file__).with_name("sixty.txt").read_text().splitlines()
    assert len(rows) == 60
    graph = [0]*60
    for i, row in enumerate(rows):
        v, *larger = map(int, row.split())
        assert v == i and larger == sorted(set(larger))
        for j in larger:
            assert i < j < 60
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    assert sum(x.bit_count() for x in graph) == 698
    for i in range(60):
        for j in range(i):
            if graph[i] >> j & 1:
                assert not graph[i] & graph[j]

    # Generate every independent set in increasing order.
    counts = [0]*61

    def visit(left, size):
        counts[size] += 1
        while left:
            u = left & -left
            left -= u
            visit(left & ~graph[u.bit_length()-1], size+1)

    visit((1 << 60)-1, 0)
    assert counts[12] and not any(counts[13:])

    # Read unordered pairs afresh. Enumerate maximal independent
    # sets by Bron-Kerbosch on the complement, using Python sets.
    edges = set()
    for row in rows:
        v, *rest = row.split()
        edges.update((int(v), int(x)) for x in rest)
    vertices = set(range(60))
    assert len(edges) == 349
    assert all(not {(x, y), (x, z), (y, z)} <= edges
               for x, y, z in combinations(range(60), 3))
    links = [{v for v in vertices-{u} if tuple(sorted((u, v))) not in edges}
             for u in vertices]
    maximal = Counter()

    def search(p, x, size):
        if not p | x:
            maximal[size] += 1
            return
        pivot = max(p | x, key=lambda v: len(links[v] & p))
        for v in p - links[pivot]:
            search(links[v] & p, links[v] & x, size+1)
            p.remove(v)
            x.add(v)

    search(vertices.copy(), set(), 0)
    assert max(maximal) == 12 and maximal[12] == counts[12]
    print("60: 349 edges, independent sets", counts[:13])
    print("60: maximal sets", sorted(maximal.items()))


def arithmetic():
    j = [[0], [4, 4], [13, 10, 10], [26, 20, 18, 16], [46, 36, 31, 27, 26]]
    for r, base, slope, upper in [(10, 320, 44, 36), (11, 408, 36, 48),
                                  (12, 512, 42, 59)]:
        by_h = []
        for h in range(8, r+1):
            vals = []
            for d in range(h, r+1):
                for b in range(d-h+1):
                    total = (8 + 2*(1+2*r-h)*h + 4*j[r-h][b]
                             + 4*h*b - 2*h*(r-d))
                    vals.append(total)
                    assert total + slope*(h-8) <= base
                    if r == 12 and d-b > h:
                        assert total + slope*(h-8) < base
                    for t in range(d, r+1):
                        assert 4*t+2*t*(r+1-t)+2*r*(t-d) <= 6*r+2*r*(r-d)
            by_h.append(max(vals))
        print("budget", r, "row maxima", by_h)
        remaining = []
        for n in range(upper+1, base//8):
            for q in range(19, n+1):
                for e in range(16, (r-8)*q+1, 2):
                    if q <= 27 and 3*e <= 2*q:
                        continue
                    d = ((base-8*n)*q - slope*e)//4
                    if d < 0:
                        continue
                    if r == 12 and q*(n-q) > 45*q - 10*e:
                        continue
                    need = (4*n - (2*r*r - 4*r - 12))*q + 11*e
                    if 3*need > 2*(max(q, 21)*(n-q)+d):
                        continue
                    remaining.append((n, q, e, d))
        if r < 12:
            assert not remaining
    assert {(n, q) for n, q, _, _ in remaining} == {(60, q) for q in range(23, 39)}
    for n, q, e, d in remaining:
        t = 2 if q <= 26 else 3 if q <= 32 else 4
        a = 2*q - 28 - 11*t
        den = min(9, 9*(t+1)-q)
        for g in (0, 1, 4):  # minimum in each saving regime
            x = (d - int(g > 0))//den
            if x < 0:
                continue
            for h in range(n-q+1):
                # Drop L by paying 6L from 3tL. For fixed H and X
                # use the least possible A+P and then least possible P.
                low = 15*e//2 - 2*q + 2*g
                extra = max(0, low - t*h - x)
                gain = 0
                if q == 23:
                    gain = (2 if not g else 1)*max(0, h-x)
                if q == 28 and g < 4:
                    gain = max(0, h-x)
                if q == 33 and g < 4:
                    gain = max(0, (4*h-low+2)//3)
                assert a*h+t*low+gain+(13-2*t)*extra > (11-t)*x

    print("60: q 23..38, all", len(remaining), "(N,q,E,D upper) rows excluded")
    print("q  E_min  t  X_max  margin before exceptional cases")
    for q in range(23, 39):
        e = min(e for _, v, e, _ in remaining if v == q)
        t = 2 if q <= 26 else 3 if q <= 32 else 4
        a = 2*q-28-11*t
        x = (32*q-42*e)//(4*min(9, 9*t+9-q))
        c = F(max(0, a), t)
        margin = min(0, a)*(60-q) + (t+c)*(15*e//2-2*q) - (11-t+c)*x
        print(q, e, t, x, margin)
    for k in range(13):
        assert 8*k-max(0, 16*k-24) <= 6*k+2*int(k == 1)
        assert 8*k-max(0, 16*k-24) <= 14
    for h in range(8, 13):
        assert h*(12-h)+[0, 2, 5, 8, 13][12-h] <= 45-10*(h-8)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    arithmetic()
    sixty()
